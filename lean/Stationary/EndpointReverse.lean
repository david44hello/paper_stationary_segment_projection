-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.EndpointMoments

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
namespace Stationary.Endpoint

variable {h : ℕ}

variable {K : Set (Vec (h+1))} {B : Set (Vec h)} {m r : Vec h → ℝ}

/-- In one dimension the central half of a symmetric interval has half
the measure. Integrating the midpoint inequality bounds the maximum by
three times the mean. -/
theorem one_bound {B : Set (Vec 1)} {f : Vec 1 → ℝ} (hB : Body B)
    (hi : IntegrableOn f B) (hf : Measurable f) (hb : ∃ C, ∀ x ∈ B, |f x| ≤ C)
    (hn : ∀ x ∈ B, 0 ≤ f x) (he : ∀ x ∈ B, f (-x) = f x)
    (hc : ConcaveOn ℝ B f) (x : Vec 1) (hx : x ∈ B) : f x ≤ 3 * avg B f := by
  let A := LinearEquiv.smulOfNeZero ℝ (Vec 1) (1/2) (by norm_num)
  have hd : |LinearMap.det A.toLinearMap| = 1/2 := by
    change |LinearMap.det ((1/2 : ℝ) • (LinearMap.id : Vec 1 →ₗ[ℝ] Vec 1))| = _
    norm_num [LinearMap.det_smul, Module.finrank_pi]
  have hh : 0 ≤ (1/2 : ℝ) := by norm_num
  have h0 : (0 : Vec 1) ∈ B := by
    simpa only [smul_neg, add_neg_cancel] using
      hB.convex hx ((hB.symm x).mp hx) hh hh (by norm_num)
  have hm := hc.2 hx ((hB.symm x).mp hx) hh hh (by norm_num)
  rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul, he x hx] at hm
  have hsub : A '' B ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [A, LinearEquiv.smulOfNeZero_apply, smul_zero, add_zero] using hB.convex hy h0 hh hh (by norm_num)
  have hpos : 0 ≤ᵐ[volume.restrict B] f := by
    filter_upwards [ae_restrict_mem hB.compact.measurableSet] with y hy
    exact hn y hy
  have hsmall := setIntegral_mono_set hi hpos (Eventually.of_forall hsub)
  rw [Zono.integral_linear A hB.compact, hd] at hsmall
  have hiA : IntegrableOn (fun y => f (A y)) B := by
    obtain ⟨C,hC⟩ := hb
    apply IntegrableOn.of_bound hB.compact.measure_lt_top
      (hf.comp A.continuous_of_finiteDimensional.measurable).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hB.compact.measurableSet] with y hy
    exact (Real.norm_eq_abs _).trans_le (hC _ (hsub ⟨y,hy,rfl⟩))
  have hj : IntegrableOn (fun y => (1/2 : ℝ)*f y) B := Integrable.const_mul hi _
  have hk : IntegrableOn (fun _ : Vec 1 => (1/2 : ℝ)*f 0) B :=
    integrableOn_const hB.compact.measure_lt_top.ne
  have hlow := setIntegral_mono_on
    (show IntegrableOn (fun y => (1/2 : ℝ)*f y + 1/2*f 0) B from hj.add hk)
    hiA hB.compact.measurableSet (by
      intro y hy
      simpa only [A, LinearEquiv.smulOfNeZero_apply, smul_zero, add_zero, smul_eq_mul] using hc.2 hy h0 hh hh (by norm_num))
  rw [integral_add hj hk, integral_const_mul, setIntegral_const, smul_eq_mul] at hlow
  rw [avg, ← mul_div_assoc, le_div_iff₀ hB.vol_pos]
  linarith only [hsmall, hlow, mul_le_mul_of_nonneg_right hm hB.vol_pos.le]

theorem one_trace {K : Set (Vec (1+1))} {B : Set (Vec 1)} {m r : Vec 1 → ℝ}
    (H : Profile K B m r) (hi : cov K = 1) :
    ((1 - (cov B)⁻¹) * (1 - (cov B)⁻¹)).trace ≤ 4 := by
  have hr : IntegrableOn r B := Forward.int_data H.data (fun _ _ u => u) (by fun_prop)
  have hb : ∃ C, ∀ x ∈ B, |r x| ≤ C := by
    obtain ⟨C, hC⟩ := H.data.bounded
    exact ⟨C, fun x hx => (hC x hx).2⟩
  have hf : IntegrableOn (fun x => Stats.R B r x * (x 0 * x 0)) B :=
    Forward.int_data H.data (fun x _ u => u / avg B r * (x 0 * x 0)) (by fun_prop)
  have hg : IntegrableOn (fun x : Vec 1 => 3 * (x 0 * x 0)) B :=
    ContinuousOn.integrableOn_compact H.data.body.compact (by fun_prop)
  have hm := Forward.avg_mono H.data.body hf hg (by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
    exact (div_le_iff₀ H.width_pos).mpr (one_bound H.data.body hr H.data.measurable_r
      hb H.data.width H.data.even (Geometry.radius_concave H.data) x hx))
  rw [H.horizontal hi, ite_eq_left rfl, Forward.avg_mul] at hm
  change 1 ≤ 3 * cov B 0 0 at hm
  have hc : 0 < cov B 0 0 := by linarith
  have h3 : (cov B 0 0)⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ hc]
    exact hm
  have h0 := inv_pos.mpr hc
  simp [Matrix.trace, Matrix.mul_apply]
  nlinarith

theorem reverse_trace (var : Inputs.QuadraticVariance) (hh : 1 ≤ h) (H : Profile K B m r)
    (hi : cov K = 1) : ((1 - (cov B)⁻¹) * (1 - (cov B)⁻¹)).trace ≤ 5.49 := by
  by_cases hh' : h = 1
  · subst h
    exact (one_trace H hi).trans (by norm_num)
  have hh2 : 2 ≤ h := by omega
  have hmean : avg B (Stats.R B r) = 1 := by
    unfold Stats.R
    rw [avg, integral_div, div_right_comm]
    exact div_self H.width_pos.ne'
  have hc : ConcaveOn ℝ B (Stats.R B r) := by
    refine ((Geometry.radius_concave H.data).smul (inv_nonneg.mpr H.width_pos.le)).congr ?_
    intro x _
    simp [Stats.R, div_eq_inv_mul]
  have hm := berwald_avg_sub_one_sq_le hh2 H.data.body (Stats.measurable_R H.data)
    (fun x hx => div_nonneg (H.data.width x hx) H.width_pos.le) hc hmean
  have hb := Reverse.trace_bound hh2 H.data.body var (Stats.measurable_R H.data)
    (Stats.R_bound H.data) hmean (H.horizontal hi)
  have hn : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hq : High.q h ≤ 1 := by
    refine (High.q_le hn).trans (sub_le_self _ ?_)
    unfold High.D
    positivity
  have hk : High.K h ≤ 5.49 := by unfold High.K; linarith only [hq]
  have ht : (h : ℝ) / (h+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (High.η_nonneg hn) (sq_nonneg _)))
    (hb.trans ?_)
  exact (mul_le_of_le_one_right (High.K_pos hn).le (hm.trans ht)).trans hk

end Stationary.Endpoint
