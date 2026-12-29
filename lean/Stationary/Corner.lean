-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Normalize
public import Segments.Residual

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

open Chord Chord.Forward Chord.Stats

variable {h : ℕ} {Q : Set (Vec h)} {r m : Vec h → ℝ} {b δ : ℝ}

/-- A weighted corner in dimension h, in coordinates with identity covariance. -/
def Corner (h : ℕ) (d : ℝ) : Prop :=
  ∃ S : Set (Vec h), Body S ∧ cov S = 1 ∧ ∃ f : Vec h → ℝ, ConcaveOn ℝ S f ∧
    (∀ x ∈ S, 0 ≤ f x) ∧ (∀ x ∈ S, f (-x) = f x) ∧ avg S f = 1 ∧
    d = (h : ℝ) - avg S (fun x => f x * normSq x)

theorem weighted_norm (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (W : Vec h ≃ₗ[ℝ] Vec h) (hw : cov (W '' Q) = 1) :
    avg Q (fun x => R Q r x * normSq (W x)) = (cov Q)⁻¹.trace := by
  let A := LinearMap.toMatrix' W.toLinearMap
  have hA (x : Vec h) : W x = A.mulVec x := by
    dsimp [A]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hC : A * cov Q * A.transpose = 1 := (Zono.cov_linear W hd.body.compact).symm.trans hw
  have hinv : (cov Q)⁻¹ = A.transpose * A := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hC
  have hq (x : Vec h) : normSq (W x) = quad (A.transpose * A) x := by
    simpa only [← hA, Matrix.one_mul, quad, Matrix.one_mulVec, normSq] using
      Chord.Reverse.quad_pullback A 1 x
  simp_rw [hq, hinv]
  exact Chord.Reverse.weighted_quad hd.body (measurable_R hd) (R_bound hd)
    (horizontal hd hb hK hi) _

theorem realize_corner (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r))
    (hi : cov (band Q m r) = 1) (hp : 0 < δ) (hl : ∀ x ∈ Q, 1-δ ≤ R Q r x) :
    ∃ d, Corner h d ∧ (1 - (cov Q)⁻¹).trace = δ * d := by
  obtain ⟨W, hw⟩ := hd.body.exists_whitening
  let f : Vec h → ℝ := fun x => residual Q r δ (W.symm x)
  have hes : (fun x => f (W x)) = residual Q r δ := by ext x; simp [f]
  refine ⟨_, ⟨W '' Q, hd.body.linear_image W, hw, f, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · have hc := residual_concave hd hb hp
    have he : W '' Q = W.symm ⁻¹' Q := by
      ext y
      exact ⟨by rintro ⟨x,hx,rfl⟩; simpa using hx,
        fun hy => ⟨W.symm y, hy, W.apply_symm_apply y⟩⟩
    rw [he]
    exact hc.comp_linearMap W.symm.toLinearMap
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [f, W.symm_apply_apply] using residual_nonneg hl hp x hx
  · rintro _ ⟨x,hx,rfl⟩
    simp [f, Stats.residual, R, hd.even x hx]
  · rw [avg_image, hes, residual_mean hd hb]
  · have hnorm : avg Q (fun x => normSq (W x)) = (h:ℝ) := by
      rw [← avg_image W Q normSq, avg_norm (hd.body.linear_image W), hw]
      simp
    have hc : Continuous W := W.continuous_of_finiteDimensional
    have hn : Continuous (fun x => normSq (W x)) := by unfold normSq dotProduct; fun_prop
    have h1 : IntegrableOn (fun x => normSq (W x)) Q :=
      hn.continuousOn.integrableOn_compact hd.body.compact
    have h2 : IntegrableOn (fun x => (R Q r x) * normSq (W x)) Q :=
      int_data hd (fun x _ y => (y / avg Q r) * normSq (W x)) (by unfold normSq dotProduct; fun_prop)
    have he : (fun x => f (W x) * normSq (W x)) =
        (fun x => normSq (W x) + δ⁻¹ * ((R Q r x) * normSq (W x) - normSq (W x))) := by
      ext x
      simp [f, Stats.residual, div_eq_mul_inv]
      ring
    have h3 : IntegrableOn (fun x => δ⁻¹ * (R Q r x * normSq (W x) - normSq (W x))) Q :=
      (h2.sub h1).const_mul δ⁻¹
    rw [avg_image, he, avg_add h1 h3, avg_mul, avg_sub h2 h1,
      hnorm, weighted_norm hd hb hK hi W hw, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin]
    field_simp
    ring

theorem reverse_small (hh : 2 ≤ h) (var : Inputs.QuadraticVariance)
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1) :
    ((1 - (cov Q)⁻¹) * (1 - (cov Q)⁻¹)).trace ≤ 5.49 * z Q r := by
  have he := reverse hh var hd hb hK hi
  have ha := High.η_nonneg (Nat.cast_nonneg (α := ℝ) h)
  have hz : 0 ≤ z Q r := average_nonneg hd.body (fun _ _ => sq_nonneg _)
  have hk : High.K h ≤ 5.49 := by
    unfold High.K High.q
    have : 0 ≤ (h:ℝ) := by positivity
    field_simp
    linarith
  exact le_trans (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))
    (he.trans (mul_le_mul_of_nonneg_right hk hz))

theorem fraction_pos (hh : 2 ≤ h) (hd : Data Q m r b) (hb : 0 < b)
    (hle : ∀ x ∈ Q, 1-δ ≤ R Q r x) (hz : 0 < z Q r) : 0 < δ := by
  by_contra! hn
  let a := Real.sqrt (z Q r) / 2
  have ha : 0 < a := by unfold a; positivity
  have hl : ∀ x ∈ Q, 1-a ≤ R Q r x := fun x hx => by linarith [hle x hx]
  have h := (residual_estimates hh hd hb hl ha).1
  unfold a at h
  rw [div_pow, Real.sq_sqrt hz.le] at h
  linarith

end Stationary
