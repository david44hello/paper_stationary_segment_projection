-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetDefs

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

open CubeCLT

theorem radius_eq (d : ℕ) (e : ℝ) :
    radius (d+2) e = Real.exp (-e / ((d : ℝ) + 1)) := by
  rw [radius]
  push_cast
  ring_nf

theorem radius_mem (d : ℕ) {e : ℝ} (he : 0 ≤ e) : radius (d+2) e ∈ Ioc (0 : ℝ) 1 := by
  rw [radius_eq]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (by positivity))⟩

theorem radius_image (d : ℕ) : radius (d+2) '' Ici 0 = Ioc (0 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨e, he, rfl⟩
    exact radius_mem d he
  · rintro ⟨hr, hr'⟩
    refine ⟨-Real.log r * ((d : ℝ) + 1),
      mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.le hr')) (by positivity), ?_⟩
    rw [radius_eq, ← neg_mul, neg_neg, mul_div_cancel_right₀ _ (by positivity),
      Real.exp_log hr]

theorem exp_nonneg_ae : ∀ᵐ e ∂expMeasure 1, 0 ≤ e := by
  rw [ae_iff]
  change (volume.withDensity (exponentialPDF 1)) {x | ¬0 ≤ x} = 0
  simp only [not_le]
  rw [show {x : ℝ | x < 0} = Iio 0 from rfl, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

theorem exp_lintegral (g : ℝ → ℝ≥0∞) :
    (∫⁻ e, g e ∂expMeasure 1) = ∫⁻ e in Ici 0, ENNReal.ofReal (Real.exp (-e)) * g e := by
  change (∫⁻ e, g e ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro e
  rw [Pi.mul_apply]
  by_cases he : 0 ≤ e
  · rw [indicator_of_mem (show e ∈ Ici (0 : ℝ) from he), exponentialPDF_of_nonneg he]
    simp
  · rw [indicator_of_notMem (show e ∉ Ici (0 : ℝ) from he), exponentialPDF_of_neg (lt_of_not_ge he),
      zero_mul]

/-- Jacobian change of variables from a rate-one exponential to the cone radius.
This form applies also to nonnegative section measures. -/
theorem radius_lintegral (d : ℕ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ e, g (radius (d+2) e) ∂expMeasure 1) =
    ENNReal.ofReal ((d : ℝ)+1) * ∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal (r^d) * g r := by
  let k := (d : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have hd : ∀ e ∈ Ici (0 : ℝ), HasDerivWithinAt (radius (d+2))
      (radius (d+2) e * (-1 / k)) (Ici 0) e := by
    intro e _
    simp_rw [funext (radius_eq d)]
    exact (((hasDerivAt_id' e).neg.div_const k).exp).hasDerivWithinAt
  have hi : InjOn (radius (d+2)) (Ici 0) := by
    intro x _ y _ h
    rw [radius_eq, radius_eq, Real.exp_injective.eq_iff] at h
    have he := congrArg (fun t => t * k) h
    simpa only [div_mul_cancel₀ _ hk.ne', neg_inj] using (show -x / k * k = -y / k * k from he)
  rw [exp_lintegral, ← restrict_Ioc_eq_restrict_Icc, ← radius_image d,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici hd hi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro e
  have hr : 0 < radius (d+2) e := Real.exp_pos _
  have hp : Real.exp (-e) = radius (d+2) e ^ (d+1) := by
    rw [radius_eq, ← Real.exp_natCast_mul, Nat.cast_add_one, mul_div_cancel₀ _ hk.ne']
  rw [hp, pow_succ, abs_mul, abs_of_pos hr, abs_div, abs_neg, abs_one, abs_of_pos hk,
    ← mul_assoc (ENNReal.ofReal ((d : ℝ) + 1)), ← mul_assoc,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end Stationary.Facet
