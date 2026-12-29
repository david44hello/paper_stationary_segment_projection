-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedRegular

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
open Segments.Chord.Forward Segments.Chord.Stats
namespace Stationary.Weight

variable {h : ℕ} {Q B : Set (Vec h)}

/-- The one-sided mean value estimate applied in either direction. -/
theorem abs_sub_le_of_right_bound {x y C : ℝ} {f g : ℝ → ℝ}
    (hc : ContinuousOn f (uIcc x y))
    (hd : ∀ z ∈ uIcc x y, HasDerivWithinAt f (g z) (Ioi z) z)
    (hg : ∀ z ∈ uIcc x y, |g z| ≤ C) :
    |f y - f x| ≤ C * |y - x| := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h] at hc hd hg
    rw [abs_of_nonneg (sub_nonneg.mpr h), ← Real.norm_eq_abs]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment hc
      (fun z hz => (hd z (Ico_subset_Icc_self hz)).Ici_of_Ioi)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hg z (Ico_subset_Icc_self hz))
      y (right_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at hc hd hg
    rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr h), ← Real.norm_eq_abs]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment hc
      (fun z hz => (hd z (Ico_subset_Icc_self hz)).Ici_of_Ioi)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hg z (Ico_subset_Icc_self hz))
      x (right_mem_Icc.mpr h)

/-- A derivative of the right derivative at one point yields the two-sided
Peano expansion there. No smoothness of the right derivative is needed on
any neighborhood. -/
theorem expansion_of_right {t q : ℝ} {f p : ℝ → ℝ} {U : Set ℝ}
    (ht : U ∈ 𝓝 t) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, HasDerivWithinAt f (p z) (Ioi z) z)
    (hp : HasDerivAt p q t) : Expansion f t (p t) q := by
  let R := fun z => f z - f t - p t * (z - t) - q * (z - t) ^ 2 / 2
  let D := fun z => p z - p t - (z - t) * q
  have hR : ContinuousOn R U := by unfold R; fun_prop
  have hdR (z : ℝ) (hz : z ∈ U) : HasDerivWithinAt R (D z) (Ioi z) z := by
    have h := ((hasDerivAt_id' z).sub_const t).hasDerivWithinAt (s := Ioi z)
    have h₁ := ((hd z hz).sub_const (f t)).sub (h.const_mul (p t))
    have h₂ := ((h.pow 2).const_mul q).div_const 2
    convert h₁.sub h₂ using 1
    unfold D
    norm_num
    ring
  rw [Expansion, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (hp.isLittleO.def (half_pos hε)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with y hy hy₀
  change y ≠ 0 at hy₀
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  have hb (z : ℝ) (hz : z ∈ uIcc t (t + y)) : |z - t| ≤ |y| := by
    simpa only [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hz
  have hball : uIcc t (t + y) ⊆ Metric.ball t δ := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hb z hz).trans_lt hy
  have hu : uIcc t (t + y) ⊆ U := fun z hz => (hδ' (hball hz)).1
  have hbound (z : ℝ) (hz : z ∈ uIcc t (t + y)) : |D z| ≤ ε / 2 * |y| := by
    have h := (hδ' (hball hz)).2
    simp only [Real.norm_eq_abs, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb z hz) (half_pos hε).le)
  have h := abs_sub_le_of_right_bound (hR.mono hu) (fun z hz => hdR z (hu hz)) hbound
  have hz : R t = 0 := by simp [R]
  rw [hz, sub_zero, add_sub_cancel_left, mul_assoc, ← sq, sq_abs] at h
  simp only [R, add_sub_cancel_left] at h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg y)]
  exact lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_ne_zero hy₀)).mpr h) (half_lt_self hε)

variable {A : ℝ → Set (Vec h)} {M : ℝ} {p : ℝ → ℝ}

theorem Sections.ae_survival_deriv (s : Sections Q A M)
    (hd : ∀ t ∈ Ioo 0 M, HasDerivWithinAt (fun u => -Real.log (survival Q A u)) (p t) (Ioi t) t) :
    ∀ᵐ t, t ∈ Ioo 0 M → HasDerivAt (survival Q A) (-(p t) * survival Q A t) t := by
  have hm : MonotoneOn (fun t => -survival Q A t) (Ico 0 M) :=
    fun _ hs _ ht hst => neg_le_neg (s.anti hs ht hst)
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with t ht ht'
  have hn := (ht (Ioo_subset_Ico_self ht')).differentiableAt (Ico_mem_nhds ht'.1 ht'.2)
  have hs : DifferentiableAt ℝ (survival Q A) t := by simpa using hn.neg
  have hs₀ := s.survival_pos (Ioo_subset_Ico_self ht')
  have h₁ := (hs.hasDerivAt.log hs₀.ne').neg
  have he : p t = -(deriv (survival Q A) t / survival Q A t) :=
    ((hd t ht').derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
      (h₁.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
  rw [he, neg_neg, div_mul_cancel₀ _ hs₀.ne']
  exact hs.hasDerivAt

theorem Sections.ae_expansion (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (hd : ∀ t ∈ Ioo 0 M, HasDerivWithinAt (fun u => -Real.log (survival Q A u)) (p t) (Ioi t) t)
    (hp : MonotoneOn p (Ioo 0 M)) :
    ∀ᵐ t, t ∈ Ioo 0 M → Expansion (fun u => Real.log (volume.real (A u))) t (-p t) (-deriv p t) := by
  have he (u : ℝ) (hu : u ∈ Ioo 0 M) :
      Real.log (volume.real (A u)) =
        Real.log (volume.real Q) - -Real.log (survival Q A u) := by
    rw [survival, Real.log_div (s.body u (Ioo_subset_Ico_self hu)).vol_pos.ne'
      s.bodyQ.vol_pos.ne']
    ring
  have hcont := (hc.subset Ioo_subset_Ico_self (convex_Ioo _ _)).continuousOn isOpen_Ioo
  have hcont' : ContinuousOn (fun u => Real.log (volume.real (A u))) (Ioo 0 M) :=
    (continuousOn_const.sub hcont.neg).congr he
  have hder (u : ℝ) (hu : u ∈ Ioo 0 M) :
      HasDerivWithinAt (fun v => Real.log (volume.real (A v))) (-p u) (Ioi u) u := by
    apply ((hd u hu).const_sub (Real.log (volume.real Q))).congr_of_eventuallyEq _ (he u hu)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hu.1 hu.2)] with v hv using he v hv
  filter_upwards [hp.ae_differentiableWithinAt_of_mem] with t ht ht'
  have hpt := ((ht ht').differentiableAt (Ioo_mem_nhds ht'.1 ht'.2)).hasDerivAt
  exact expansion_of_right (p := fun u => -p u) (Ioo_mem_nhds ht'.1 ht'.2)
    hcont' hder hpt.neg

end Stationary.Weight

