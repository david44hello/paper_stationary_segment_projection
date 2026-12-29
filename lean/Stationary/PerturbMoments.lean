-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.PerturbSymmetry

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Perturb
open Facet Chord.Geometry
variable {h : ℕ} {R : Rows h}

open Chord.Forward
variable {s t : ℝ}

theorem int_B (hR : Facet.Frame R) {f : Vec h → ℝ} (hf : Continuous f) :
    IntegrableOn f (B R) := hf.continuousOn.integrableOn_compact (body_B hR).compact

theorem avg_add_B (hR : Facet.Frame R) {f g : Vec h → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (B R) (fun x => f x + g x) = avg (B R) f + avg (B R) g :=
  avg_add (int_B hR hf) (int_B hR hg)

theorem avg_sub_B (hR : Facet.Frame R) {f g : Vec h → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (B R) (fun x => f x - g x) = avg (B R) f - avg (B R) g :=
  avg_sub (int_B hR hf) (int_B hR hg)

theorem avg_width (hR : Facet.Frame R) (s : ℝ) :
    avg (B R) (fun x => W R x + s) = P R + s := by
  rw [avg_add_B hR (cont_W R) continuous_const, avg_const (body_B hR)]
  rfl

theorem integral_eq_avg (hR : Facet.Frame R) (f : Vec h → ℝ) :
    (∫ x in B R, f x) = volume.real (B R) * avg (B R) f := by
  rw [avg, mul_div_cancel₀ _ (body_B hR).vol_pos.ne']

theorem volume_V (hR : Facet.Frame R) :
    volume.real (V R) = 2 * volume.real (B R) * P R := by
  have he := Chord.volume_band (m := m R) (r := W R) (body_B hR).compact.measurableSet
    (compact_V hR).measurableSet (compact_V hR).measure_lt_top (fun _ hx => hx.2)
  rw [integral_const_mul, integral_eq_avg hR, ← mul_assoc] at he
  exact he

theorem P_pos (hR : Facet.Frame R) : 0 < P R := by
  have hv := (body_V hR).vol_pos
  rw [volume_V hR] at hv
  exact pos_of_mul_pos_right hv (mul_nonneg zero_le_two (body_B hR).vol_pos.le)

theorem volume_K (hR : Facet.Frame R) (hs : 0 ≤ s) :
    volume.real ((F hR).K s) = 2 * volume.real (B R) * (P R + s) := by
  have hk := (body_K hR hs).compact
  rw [K_eq hR hs] at hk ⊢
  rw [Chord.volume_band (body_B hR).compact.measurableSet hk.measurableSet hk.measure_lt_top
    (fun _ hx => add_nonneg hx.2 hs), integral_const_mul, integral_eq_avg hR, avg_width hR,
    ← mul_assoc]

theorem fraction (hR : Facet.Frame R) (hs : 0 ≤ s) :
    (F hR).fraction s = P R / (P R + s) := by
  rw [Family.fraction, F_V, volume_V hR, volume_K hR hs]
  exact mul_div_mul_left _ _ (mul_pos zero_lt_two (body_B hR).vol_pos).ne'

theorem b_nonneg_iff (hR : Facet.Frame R) (ht : 0 < t) :
    0 ≤ b R t ↔ t ≤ Real.sqrt ((h : ℝ)+1) / P R := by
  rw [b, sub_nonneg, le_div_iff₀ ht, le_div_iff₀ (P_pos hR), mul_comm]

theorem b_pos_iff (hR : Facet.Frame R) (ht : 0 < t) :
    0 < b R t ↔ t < Real.sqrt ((h : ℝ)+1) / P R := by
  rw [b, sub_pos, lt_div_iff₀ ht, lt_div_iff₀ (P_pos hR), mul_comm]

theorem fraction_eq (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    (F hR).fraction (b R t) = t * P R / Real.sqrt ((h : ℝ)+1) := by
  rw [fraction hR ((b_nonneg_iff hR ht).mpr hu), b, add_sub_cancel, div_div_eq_mul_div,
    mul_comm]

/-- Inverse parameterization, including the unextended body at s=0. -/
def param (R : Rows h) (s : ℝ) := Real.sqrt ((h : ℝ)+1) / (P R + s)

theorem param_mem (hR : Facet.Frame R) (hs : 0 ≤ s) :
    param R s ∈ Ioc (0 : ℝ) (Real.sqrt ((h : ℝ)+1) / P R) := by
  have hp := P_pos hR
  exact ⟨div_pos (by positivity) (by positivity),
    div_le_div_of_nonneg_left (by positivity) hp (le_add_of_nonneg_right hs)⟩

theorem b_param (R : Rows h) (s : ℝ) : b R (param R s) = s := by
  have hn : 0 < Real.sqrt ((h : ℝ)+1) := by positivity
  rw [b, param, div_div_cancel₀ hn.ne', add_sub_cancel_left]

theorem param_b (R : Rows h) (t : ℝ) : param R (b R t) = t := by
  have hn : 0 < Real.sqrt ((h : ℝ)+1) := by positivity
  rw [param, b, add_sub_cancel, div_div_cancel₀ hn.ne']

/-- Radius normalized by the mean half-length for an arbitrary nonnegative extension. -/
def weight (R : Rows h) (s : ℝ) (x : Vec h) := (W R x + s) / (P R + s)

@[fun_prop] theorem cont_weight (R : Rows h) (s : ℝ) : Continuous (weight R s) := by
  unfold weight
  fun_prop

@[fun_prop] theorem cont_density (R : Rows h) (t : ℝ) : Continuous (density R t) := by
  unfold density
  fun_prop

theorem perm_weight (hR : Facet.Frame R) (s : ℝ) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h) :
    weight R s (perm hR σ x) = weight R s x := by rw [weight, perm_W]; rfl

theorem weight_b (R : Rows h) (ht : 0 < t) : weight R (b R t) = density R t := by
  funext x
  unfold weight b density
  rw [add_sub_cancel]
  field_simp
  ring

theorem avg_density (hR : Facet.Frame R) (t : ℝ) : avg (B R) (density R t) = 1 := by
  have he : density R t =
      fun x => 1 + (t / Real.sqrt ((h : ℝ)+1)) * (W R x - P R) := by
    ext x
    unfold density
    ring
  rw [he, avg_add_B hR continuous_const (by fun_prop), avg_const (body_B hR), avg_mul,
    avg_sub_B hR (cont_W R) continuous_const, avg_const (body_B hR)]
  simp [P]


theorem weighted_integral (hR : Facet.Frame R) (hs : 0 ≤ s) (g : Vec h → ℝ) :
    (∫ x in B R, 2 * (W R x + s) * g x) / volume.real ((F hR).K s) =
      avg (B R) (fun x => weight R s x * g x) := by
  have hp := (add_pos_of_pos_of_nonneg (P_pos hR) hs)
  have hq := (body_B hR).vol_pos
  have he (x : Vec h) : weight R s x * g x =
      (2 * (P R + s))⁻¹ * (2 * (W R x + s) * g x) := by
    unfold weight
    field_simp
  simp_rw [he]
  rw [avg, integral_const_mul, volume_K hR hs]
  field_simp

/-- The actual horizontal marginal on the extended body, tested on continuous functions. -/
theorem avg_horizontal (hR : Facet.Frame R) (hs : 0 ≤ s) {f : Vec h → ℝ} (hf : Continuous f) :
    avg ((F hR).K s) (fun z => f (proj h z)) =
      avg (B R) (fun x => weight R s x * f x) := by
  rw [← weighted_integral hR hs, avg]
  congr 1
  have hk := (body_K hR hs).compact
  rw [K_eq hR hs] at hk ⊢
  rw [Chord.integral_band (f := fun z => f (proj h z)) (body_B hR).compact.measurableSet hk.measurableSet
    ((hf.comp (proj h).continuous_of_finiteDimensional).continuousOn.integrableOn_compact hk)]
  refine setIntegral_congr_fun (body_B hR).compact.measurableSet fun x hx => ?_
  change (∫ t in Icc (m R x - (W R x + s)) (m R x + (W R x + s)),
    f (proj h (pt x t))) = _
  simp only [proj_pt, setIntegral_const, smul_eq_mul]
  rw [Real.volume_real_Icc_of_le (by linarith [hx.2])]
  ring

theorem cov_K_apply (hR : Facet.Frame R) (hs : 0 ≤ s) (i j : Fin (h+1)) :
    cov ((F hR).K s) i j = avg (B R) (fun x => weight R s x *
      (pt x (m R x) i * pt x (m R x) j +
        (if i = 0 ∧ j = 0 then 1 else 0) * (W R x + s)^2 / 3)) := by
  rw [← weighted_integral hR hs, cov, Matrix.of_apply, avg]
  congr 1
  have hk := (body_K hR hs).compact
  rw [K_eq hR hs] at hk ⊢
  exact Chord.integral_band_mul (body_B hR).compact.measurableSet hk.measurableSet
    (fun _ hx => add_nonneg hx.2 hs) i j
    (((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact hk)

theorem cov_mixed (hR : Facet.Frame R) (hs : 0 ≤ s) (i : Fin h) :
    cov ((F hR).K s) 0 i.succ = 0 := by
  rw [cov_K_apply hR hs]
  simp only [pt, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, and_false, ite_false,
    zero_mul, zero_div, add_zero, ← mul_assoc]
  exact avg_first_zero hR (g := fun x => weight R s x * m R x)
    (by fun_prop) (fun σ x => by rw [perm_weight, perm_m]) i

theorem cov_mixed' (hR : Facet.Frame R) (hs : 0 ≤ s) (i : Fin h) :
    cov ((F hR).K s) i.succ 0 = 0 := by
  rw [← cov_mixed hR hs i]
  exact congrArg (avg ((F hR).K s)) (funext fun _ => mul_comm _ _)

theorem cov_horizontal (hR : Facet.Frame R) (hs : 0 ≤ s) (i j : Fin h) :
    cov ((F hR).K s) i.succ j.succ =
      avg (B R) (fun x => weight R s x * normSq x) / h * (1 : Mat h) i j := by
  rw [cov_K_apply hR hs]
  simp only [pt, Fin.cons_succ, Fin.succ_ne_zero, false_and, ite_false, zero_mul,
    zero_div, add_zero, ← mul_assoc]
  exact avg_second hR (cont_weight R s) (perm_weight hR s) i j

theorem cov_vertical (hR : Facet.Frame R) (hs : 0 ≤ s) :
    cov ((F hR).K s) 0 0 =
      avg (B R) (fun x => weight R s x * ((m R x)^2 + (W R x + s)^2 / 3)) := by
  rw [cov_K_apply hR hs]
  simp [sq]

theorem det_cov_K (hR : Facet.Frame R) (hs : 0 ≤ s) :
    (cov ((F hR).K s)).det = cov ((F hR).K s) 0 0 *
      (avg (B R) (fun x => weight R s x * normSq x) / h)^h := by
  let a := avg (B R) (fun x => weight R s x * normSq x) / h
  let v := cov ((F hR).K s) 0 0
  have he : cov ((F hR).K s) = Matrix.diagonal (pt (fun _ => a) v) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Ne.symm (Fin.succ_ne_zero _), Matrix.diagonal_apply, cov_mixed hR hs, cov_mixed' hR hs,
        cov_horizontal hR hs, Matrix.one_apply, pt, a, v]
  rw [he, Matrix.det_diagonal, Fin.prod_univ_succ]
  change v * (∏ i : Fin h, pt (fun _ => a) v i.succ) = v * a^h
  simp [pt]

end Stationary.Perturb
