-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Segments.Spectral

@[expose] public section

/-!
# Loss under projection

Section 5 uses the common eigenbasis of the horizontal covariance and its
inverse. Section 3 uses the same spectral estimate with a small inverse
perturbation. All traces below are over the horizontal space.
-/

namespace Stationary.Loss

open Segments Segments.Spectral

variable {h : ℕ} {C : Mat h} {a D k p A : ℝ}

/-! ## Section 5 -/

/-- Weighted Young inequality on the simultaneous eigenvalues of H and J. -/
theorem trace_young (hc : C.PosDef) :
    2 * ((C - 1) * (1 - C⁻¹)).trace ≤
      5 / 4 * ((C - 1) * (C - 1)).trace + 4 / 5 * ((1 - C⁻¹) * (1 - C⁻¹)).trace := by
  rw [trace_HJ hc, trace_H_sq hc, trace_J_sq hc, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [sq_nonneg (5 * Spectral.p hc i - 4 * q hc i)]

/-- The logarithmic remainder with the mixed trace eliminated. -/
theorem log_det_ge_young (hc : C.PosDef) :
    (C - 1).trace - 3 / 8 * ((C - 1) * (C - 1)).trace -
      2 / 15 * ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ Real.log C.det := by
  have hy := trace_young hc
  rw [trace_HJ_eq hc] at hy
  linarith only [hy, log_det_ge hc]

/-- Keeping the square records the optimum at a = 4/3 for any variance bound k. -/
theorem log_det_ge_of_traces (hc : C.PosDef) (ht : 2 + D - a ≤ (C - 1).trace)
    (hH : ((C - 1) * (C - 1)).trace ≤ k - a ^ 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ k) :
    D + 4 / 3 - 61 / 120 * k + 3 / 8 * (a - 4 / 3) ^ 2 ≤ Real.log C.det := by
  linarith only [log_det_ge_young hc, ht, hH, hJ]

theorem log_det_lower (hc : C.PosDef) (ht : 2 + D - a ≤ (C - 1).trace)
    (hH : ((C - 1) * (C - 1)).trace ≤ 5.49 - a ^ 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49) :
    D - 1.46 < Real.log C.det := by
  linarith only [log_det_ge_of_traces hc ht hH hJ, sq_nonneg (a - 4 / 3)]

theorem log_det_upper (hc : C.PosDef) (ha : -1 ≤ a) (ht : (C - 1).trace ≤ 2 + D - a) :
    Real.log C.det ≤ 3 + D := by
  linarith only [log_det_le_trace_H hc, ha, ht]

theorem ratio_eq_exp (hc : C.PosDef) :
    3 / (p ^ 2 * C.det) = 3 / p ^ 2 * Real.exp (-Real.log C.det) := by
  rw [Real.exp_neg, Real.exp_log hc.det_pos, ← div_eq_mul_inv, div_div]

/-- The upper side of (5.1) uses only the lower trace estimate. -/
theorem loss_upper (hc : C.PosDef) (ht : 2 + D - a ≤ (C - 1).trace)
    (hH : ((C - 1) * (C - 1)).trace ≤ 5.49 - a ^ 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49) :
    3 / (p ^ 2 * C.det) ≤ 3 / p ^ 2 * Real.exp (1.46 - D) := by
  rw [ratio_eq_exp hc]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  linarith only [log_det_lower hc ht hH hJ]

/-- Equation (5.1) for the normalized ratio. -/
theorem loss_bounds (hc : C.PosDef) (ha : -1 ≤ a) (ht : (C - 1).trace = 2 + D - a)
    (hH : ((C - 1) * (C - 1)).trace ≤ 5.49 - a ^ 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49) :
    3 / p ^ 2 * Real.exp (-D - 3) ≤ 3 / (p ^ 2 * C.det) ∧
      3 / (p ^ 2 * C.det) ≤ 3 / p ^ 2 * Real.exp (1.46 - D) := by
  refine ⟨?_, loss_upper hc ht.ge hH hJ⟩
  rw [ratio_eq_exp hc]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  linarith only [log_det_upper hc ha ht.le]

/-- The projection estimate gives the dimensional factor without a sign assumption on A. -/
theorem prefactor_le {n : ℕ} (hp : 0 < p) (hproj : 1 / (2 * p) ≤ A * Real.sqrt n) :
    3 / p ^ 2 ≤ 12 * A ^ 2 * n := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * p)) hproj 2
  rw [mul_pow A, Real.sq_sqrt (Nat.cast_nonneg n)] at hs
  calc
    _ = 12 * (1 / (2 * p)) ^ 2 := by field_simp; ring
    _ ≤ _ := by linarith only [hs]

/-- The stationary bound with an explicit absolute constant. -/
theorem stationary_bound {n : ℕ} (hc : C.PosDef) (ht : 2 - a ≤ (C - 1).trace)
    (hH : ((C - 1) * (C - 1)).trace ≤ 5.49 - a ^ 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49)
    (hp : 0 < p) (hproj : 1 / (2 * p) ≤ A * Real.sqrt n) :
    3 / (p ^ 2 * C.det) ≤ (12 * A ^ 2 * Real.exp 1.46) * n := by
  have h0 : 2 + (0 : ℝ) - a ≤ (C - 1).trace := by simpa only [add_zero] using ht
  refine (loss_upper hc h0 hH hJ).trans ?_
  rw [sub_zero, mul_right_comm (12 * A ^ 2)]
  exact mul_le_mul_of_nonneg_right (prefactor_le hp hproj) (Real.exp_pos _).le

/-! ## Taylor estimates for Section 3 -/

variable {δ b B z u : ℝ}

/-- In the common eigenbasis, pᵢ = λᵢ qᵢ. -/
theorem p_eq_eigenvalue_mul_q (hc : C.PosDef) (i : Fin h) :
    Spectral.p hc i = hc.isHermitian.eigenvalues i * q hc i := by
  rw [p_eq, one_sub_q, div_inv_eq_mul, mul_comm]

/-- Each eigenvalue of J is bounded by its Frobenius norm. -/
theorem abs_q_le (hc : C.PosDef) (hδ : 0 ≤ δ)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ δ ^ 2) (i : Fin h) :
    |q hc i| ≤ δ := by
  rw [trace_J_sq hc] at hJ
  apply abs_le_of_sq_le_sq _ hδ
  exact (Finset.single_le_sum (f := fun j => q hc j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hJ

/-- Small J puts the eigenvalues of C between 1 − δ and 1 + 2δ. -/
theorem eigenvalue_bounds (hc : C.PosDef) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ δ ^ 2) (i : Fin h) :
    1 - δ ≤ hc.isHermitian.eigenvalues i ∧ hc.isHermitian.eigenvalues i ≤ 1 + 2 * δ := by
  have hq := abs_le.mp (abs_q_le hc hδ hJ i)
  have hd := sub_pos.mpr (q_lt_one hc i)
  have he : hc.isHermitian.eigenvalues i = 1 / (1 - q hc i) := by
    rw [one_sub_q, one_div, inv_inv]
  rw [he, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · have hl : 1 - δ ≤ 1 + q hc i := by linarith only [hq.1]
    nlinarith only [mul_le_mul_of_nonneg_right hl hd.le, sq_nonneg (q hc i)]
  · nlinarith only [mul_le_mul_of_nonneg_left hq.2 (by positivity : 0 ≤ 1 + 2 * δ),
      mul_nonneg hδ (by linarith only [hδ'] : 0 ≤ 1 - 2 * δ)]

/-- Trace comparisons from a spectral interval for C. No smallness is needed here. -/
theorem trace_comparison (hc : C.PosDef)
    (he : ∀ i, b ≤ hc.isHermitian.eigenvalues i ∧ hc.isHermitian.eigenvalues i ≤ B) :
    b * ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ (C - 1).trace - (1 - C⁻¹).trace ∧
    (C - 1).trace - (1 - C⁻¹).trace ≤ B * ((1 - C⁻¹) * (1 - C⁻¹)).trace ∧
    ((C - 1) * (C - 1)).trace ≤ B ^ 2 * ((1 - C⁻¹) * (1 - C⁻¹)).trace := by
  rw [← trace_HJ_eq hc, trace_HJ hc, trace_H_sq hc, trace_J_sq hc]
  simp only [Finset.mul_sum, p_eq_eigenvalue_mul_q, mul_pow, mul_assoc, ← sq]
  refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_,
    Finset.sum_le_sum fun i _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (he i).1 (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (he i).2 (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hc.eigenvalues_pos i).le (he i).2 2) (sq_nonneg _)

/-- Applying the logarithmic remainder to C⁻¹ supplies the other side of Taylor's estimate. -/
theorem log_gap_lower (hc : C.PosDef) :
    2 / 3 * ((C - 1).trace - (1 - C⁻¹).trace) -
      ((1 - C⁻¹) * (1 - C⁻¹)).trace / 6 ≤ (C - 1).trace - Real.log C.det := by
  have hi := log_det_ge hc.inv
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc.det_pos.ne'),
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv,
    ← neg_sub (1 : Mat h) C⁻¹, ← neg_sub C (1 : Mat h),
    neg_mul_neg, Matrix.trace_neg, Matrix.trace_neg] at hi
  linarith only [hi]

/-- Dimension-free, two-sided remainders, including the case J = 0. -/
theorem taylor_bounds (hc : C.PosDef) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ δ ^ 2) :
    (1 - δ) * ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ (C - 1).trace - (1 - C⁻¹).trace ∧
    (C - 1).trace - (1 - C⁻¹).trace ≤ (1 + 2 * δ) * ((1 - C⁻¹) * (1 - C⁻¹)).trace ∧
    (1 / 2 - 2 / 3 * δ) * ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ (C - 1).trace - Real.log C.det ∧
    (C - 1).trace - Real.log C.det ≤
      (1 / 2 + 5 / 3 * δ) * ((1 - C⁻¹) * (1 - C⁻¹)).trace := by
  obtain ⟨hl, hu, hh⟩ := trace_comparison hc (eigenvalue_bounds hc hδ hδ' hJ)
  refine ⟨hl, hu, ?_, ?_⟩
  · linarith only [hl, log_gap_lower hc]
  · have hr := mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hδ')) (trace_J_sq_nonneg hc)
    linarith only [log_det_ge hc, hh, hu, hr]

/-- Section 3 with explicit constants. Here D denotes the fraction of volume
left after deletion, in contrast to the derivative used in Section 5. -/
theorem taylor_of_moments (hc : C.PosDef) (hD : 0 ≤ D) (hD' : D ≤ 1 / 5)
    (hz : z ≤ D ^ 2) (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49 * z) :
    (C - 1).trace - Real.log C.det ≤
      (1 / 2 + 4 * D) * ((1 - C⁻¹) * (1 - C⁻¹)).trace ∧
    0 ≤ (C - 1).trace - (1 - C⁻¹).trace ∧
    (C - 1).trace - (1 - C⁻¹).trace ≤ 10.98 * z := by
  have hs : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ (12 / 5 * D) ^ 2 := by
    linarith only [hJ, hz, sq_nonneg D]
  obtain ⟨_, ht, _, hl⟩ := taylor_bounds hc (by positivity : 0 ≤ 12 / 5 * D)
    (by linarith only [hD']) hs
  refine ⟨by linarith only [hl], trace_diff_nonneg hc, ht.trans ?_⟩
  calc
    _ ≤ 2 * ((1 - C⁻¹) * (1 - C⁻¹)).trace :=
      mul_le_mul_of_nonneg_right (by linarith only [hD']) (trace_J_sq_nonneg hc)
    _ ≤ _ := by linarith only [hJ]

/-- Reversal of the normalized ratio implies the logarithmic comparison.
Positivity of u follows from the ratio inequality itself. -/
theorem log_le_of_reversal (hc : C.PosDef) (hr : 1 ≤ 1 / (u * C.det)) :
    Real.log u ≤ -Real.log C.det := by
  rw [one_div] at hr
  have hpos := inv_pos.mp (zero_lt_one.trans_le hr)
  have hu : u ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hl := Real.log_nonneg hr
  rw [Real.log_inv, Real.log_mul hu hc.det_pos.ne'] at hl
  linarith only [hl]

/-- The upper bound for tr H + log u has limiting coefficient 2.745. -/
theorem log_bound_of_reversal (hc : C.PosDef) (hD : 0 ≤ D) (hD' : D ≤ 1 / 5)
    (hz : z ≤ D ^ 2) (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49 * z)
    (hr : 1 ≤ 1 / (u * C.det)) :
    (C - 1).trace + Real.log u ≤ (2.745 + 21.96 * D) * z := by
  have hl := (taylor_of_moments hc hD hD' hz hJ).1
  have hu := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 1 / 2 + 4 * D)
  linarith only [hl, hu, log_le_of_reversal hc hr]

/-- A fixed coefficient strictly below three for use in the cutoff argument. -/
theorem small_J_bounds (hc : C.PosDef) (hD : 0 ≤ D) (hD' : D ≤ 0.01)
    (hz : z ≤ D ^ 2) (hJ : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49 * z)
    (hr : 1 ≤ 1 / (u * C.det)) :
    (C - 1).trace + Real.log u ≤ 2.97 * z ∧
    (C - 1).trace - (1 - C⁻¹).trace ≤ 11 * z := by
  have hz0 : 0 ≤ z := by linarith only [hJ, trace_J_sq_nonneg hc]
  have hd : D ≤ 1 / 5 := by linarith only [hD']
  refine ⟨(log_bound_of_reversal hc hD hd hz hJ hr).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hD']) hz0
  · linarith only [(taylor_of_moments hc hD hd hz hJ).2.2, hz0]

open Filter
open scoped Topology

/-- The two conclusions used by the lower-threshold argument. Both the
dimension and the covariance may vary with the index. -/
theorem eventual_trace_bounds {ι : Type*} {l : Filter ι} {D z u H J : ι → ℝ}
    (hd : Tendsto D l (𝓝 0)) (hz : ∀ᶠ i in l, z i ≤ D i ^ 2)
    (hm : ∀ᶠ i in l, ∃ h : ℕ, ∃ C : Mat h, C.PosDef ∧
      H i = (C - 1).trace ∧ J i = (1 - C⁻¹).trace ∧
      ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49 * z i ∧ 1 ≤ 1 / (u i * C.det)) :
    (∃ c : ℝ, c < 3 ∧ ∀ᶠ i in l, H i + Real.log (u i) ≤ c * z i) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, H i - J i ≤ ε := by
  have hsmall : ∀ᶠ i in l, |D i| < 0.01 :=
    hd.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 0.01))
  have hb : ∀ᶠ i in l, H i + Real.log (u i) ≤ 2.97 * z i ∧ H i - J i ≤ 11 * D i ^ 2 := by
    filter_upwards [hm, hz, hsmall] with i hi hzi hdi
    obtain ⟨h, C, hc, hH, hJ, hs, hr⟩ := hi
    rw [hH, hJ]
    have ht := small_J_bounds hc (abs_nonneg (D i)) hdi.le (by rwa [sq_abs]) hs hr
    exact ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left hzi (by norm_num))⟩
  refine ⟨⟨2.97, by norm_num, hb.mono fun _ hi => hi.1⟩, ?_⟩
  intro ε hε
  have ht : Tendsto (fun i => 11 * D i ^ 2) l (𝓝 0) := by
    simpa using (hd.pow 2).const_mul 11
  filter_upwards [hb, ht.eventually (gt_mem_nhds hε)] with i hi hlt
  exact hi.2.trans hlt.le

end Stationary.Loss
