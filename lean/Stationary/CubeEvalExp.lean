-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace Stationary.CubeEval

lemma exp_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure 1) = ∫ x in Ioi 0, f x * Real.exp (-x) := by
  change (∫ x, f x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : 0 ≤ x
  · simp [hx, exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  · simp [hx, exponentialPDF_of_neg (not_le.mp hx)]

lemma exp_tail_integral (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in Ici a, f x ∂expMeasure 1) =
      ∫ x in Ioi (max 0 a), f x * Real.exp (-x) := by
  rw [← integral_indicator measurableSet_Ici, exp_integral,
    ← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : 0 ≤ x <;> by_cases ha : a ≤ x <;> simp [hx, ha, max_le_iff]

lemma exp_first_int {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi a) := by
  have h : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) zero_lt_one
  exact h.mono_set (Ioi_subset_Ioi ha)

/-- Integration by parts gives the first moment in the exponential upper tail. -/
lemma exp_first {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi a, x * Real.exp (-x)) = (a + 1) * Real.exp (-a) := by
  have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x := by
    simpa using! (hasDerivAt_id' x).neg.exp.neg
  have hz : Tendsto (fun x => x * -Real.exp (-x)) (𝓝[>] a) (𝓝 (a * -Real.exp (-a))) :=
    (show Continuous (fun x => x * -Real.exp (-x)) by fun_prop).continuousWithinAt
  have ht : Tendsto (fun x => x * -Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_neg, neg_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
  have hi : IntegrableOn (fun x : ℝ => 1 * -Real.exp (-x)) (Ioi a) := by
    simpa using (integrableOn_exp_neg_Ioi a).neg
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => x) (u' := fun _ => 1) (v := fun x => -Real.exp (-x))
    (v' := fun x => Real.exp (-x)) (a := a)
    (fun x _ => hasDerivAt_id' x) (fun x _ => hd x) (exp_first_int ha) hi hz ht
  simp only [one_mul, integral_neg, integral_exp_neg_Ioi] at h
  rw [h]
  ring

lemma exp_int : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  apply Integrable.of_integral_ne_zero
  rw [exp_integral, exp_first le_rfl]
  norm_num

lemma exp_tail_mass (a : ℝ) :
    (∫ _ in Ici a, (1 : ℝ) ∂expMeasure 1) = Real.exp (-(max 0 a)) := by
  rw [exp_tail_integral]
  simp only [one_mul, integral_exp_neg_Ioi]

lemma exp_tail_const (a b : ℝ) :
    (∫ _ in Ici a, b ∂expMeasure 1) = Real.exp (-(max 0 a)) * b := by
  rw [← exp_tail_mass, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]

/-- Unnormalized mean excess. At a nonnegative cutoff it equals the tail mass. -/
lemma exp_tail_excess (a : ℝ) :
    (∫ x in Ici a, x - a ∂expMeasure 1) =
      (max 0 a + 1 - a) * Real.exp (-(max 0 a)) := by
  rw [exp_tail_integral]
  simp_rw [sub_mul]
  rw [integral_sub (exp_first_int (le_max_left 0 a))
      ((integrableOn_exp_neg_Ioi _).const_mul a),
    exp_first (le_max_left 0 a), integral_const_mul, integral_exp_neg_Ioi]

end Stationary.CubeEval
