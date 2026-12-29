-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CoefficientsDefs
public import Stationary.PerturbTransfer

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Perturb
open Facet Chord.Geometry
variable {h : ℕ} {R : Rows h}

open Chord.Forward
variable {s t : ℝ}

/-- The ratio as a polynomial on the entire closed parameter interval.
At zero this is the limit corresponding to infinite segment length. -/
def profile (R : Rows h) (t : ℝ) :=
  (1 - Coefficients.a R * t / (h : ℝ))^h *
    (1 + Coefficients.b R * t^2 + Coefficients.d R * t^3)

@[simp] theorem profile_zero (R : Rows h) : profile R 0 = 1 := by simp [profile]

@[fun_prop] theorem continuous_profile (R : Rows h) : Continuous (profile R) := by
  unfold profile
  fun_prop

theorem a_eq_beta (hR : Facet.Frame R) :
    Coefficients.a R = beta R * h / ((h : ℝ)+1) := by
  have he := horizontal_factor hR 1
  have he' : 1 / Real.sqrt ((h : ℝ)+1) * cross R normSq / avg (B R) normSq =
      -(beta R / ((h : ℝ)+1)) := by
    rw [mul_one, sub_eq_add_neg] at he
    exact add_left_cancel he
  calc
    _ = -(h : ℝ) * (1 / Real.sqrt ((h : ℝ)+1) * cross R normSq / avg (B R) normSq) := by
      unfold Coefficients.a
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [he']; ring

theorem density_cube (hR : Facet.Frame R) (t : ℝ) :
    avg (B R) (fun x => density R t x ^ 3) =
      1 + 3 * (t / Real.sqrt ((h : ℝ)+1))^2 * avg (B R) (fun x => (W R x - P R)^2) +
        (t / Real.sqrt ((h : ℝ)+1))^3 * avg (B R) (fun x => (W R x - P R)^3) := by
  let k := t / Real.sqrt ((h : ℝ)+1)
  have he (x : Vec h) : density R t x ^ 3 =
      (1 + (3*k) * (W R x - P R)) + 3*k^2 * (W R x - P R)^2 +
        k^3 * (W R x - P R)^3 := by
    unfold density k
    ring
  simp_rw [he]
  rw [avg_add_B hR (by fun_prop) (by fun_prop), avg_add_B hR (by fun_prop) (by fun_prop),
    avg_add_B hR continuous_const (by fun_prop), avg_const (body_B hR),
    avg_mul (B R) (3*k), avg_sub_B hR (cont_W R) continuous_const,
    avg_const (body_B hR), avg_mul (B R) (3*k^2), avg_mul (B R) (k^3)]
  simp only [show avg (B R) (W R) = P R from rfl, sub_self, mul_zero, add_zero]
  rfl

theorem vertical_polynomial (hR : Facet.Frame R) (t : ℝ) :
    avg (B R) (fun x => density R t x ^ 3) +
        t^2 * avg (B R) (fun x => midSq R x * density R t x) =
      1 + Coefficients.b R * t^2 + Coefficients.d R * t^3 := by
  have he (x : Vec h) : midSq R x * density R t x = density R t x * midSq R x :=
    mul_comm _ _
  simp_rw [he]
  rw [density_cube hR, avg_density_mul hR t (cont_midSq R), div_pow _ _ 2,
    Real.sq_sqrt (by positivity), div_pow _ _ 3]
  unfold Coefficients.b Coefficients.d
  ring

theorem horizontal_polynomial (hR : Facet.Frame R) (t : ℝ) :
    (1 + t / Real.sqrt ((h : ℝ)+1) * cross R normSq / avg (B R) normSq)^h =
      (1 - Coefficients.a R * t / (h : ℝ))^h := by
  by_cases hh : h = 0
  · simp [hh]
  rw [horizontal_factor hR, a_eq_beta hR]
  congr 2
  have hn : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  field_simp

/-- Equation (4.1) in the coefficients used for the maximization argument. -/
theorem ratio_polynomial (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    (F hR).ratio (b R t) =
      (1 - Coefficients.a R * t / (h : ℝ))^h *
        (1 + Coefficients.b R * t^2 + Coefficients.d R * t^3) := by
  rw [ratio_upper hR ht hu, horizontal_polynomial hR, vertical_polynomial hR]

theorem ratio_profile (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    (F hR).ratio (b R t) = profile R t :=
  ratio_polynomial hR ht hu

theorem ratio_param (hR : Facet.Frame R) (hs : 0 ≤ s) :
    (F hR).ratio s = profile R (param R s) := by
  rw [← ratio_profile hR (param_mem hR hs).1 (param_mem hR hs).2, b_param]

open Filter Topology in
/-- The right limit of the actual ratio implements the convention at t=0. -/
theorem tendsto_ratio_zero (hR : Facet.Frame R) :
    Tendsto (fun t => (F hR).ratio (b R t)) (𝓝[>] 0) (𝓝 1) := by
  have he : Tendsto (profile R) (𝓝[>] 0) (𝓝 1) := by
    rw [← profile_zero R]
    exact (continuous_profile R).continuousAt.continuousWithinAt
  refine he.congr' ?_
  have hu : 0 < Real.sqrt ((h : ℝ)+1) / P R := div_pos (by positivity) (P_pos hR)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with t ht ht'
  exact (ratio_profile hR ht (le_of_lt ht')).symm

/-- The explicit segment length at the strict maximum is strong. -/
theorem strong (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t < Real.sqrt ((h : ℝ)+1) / P R) (hv : 1 < profile R t)
    (hm : ∀ u ∈ Icc (0 : ℝ) (Real.sqrt ((h : ℝ)+1) / P R), u ≠ t → profile R u < profile R t) :
    (F hR).strong (b R t) :=
  strong_of_ratio hR (fun _ => ratio_profile hR) ht hu hv
    (fun u h => hm u ⟨h.1.le, h.2⟩)

/-- The same strong example realizes the predicted scaled deletion fraction. -/
theorem exists_strong (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t < Real.sqrt ((h : ℝ)+1) / P R) (hv : 1 < profile R t)
    (hm : ∀ u ∈ Icc (0 : ℝ) (Real.sqrt ((h : ℝ)+1) / P R), u ≠ t → profile R u < profile R t) :
    ∃ s : ℝ, (F hR).strong s ∧ Real.sqrt ((h : ℝ)+1) * (F hR).fraction s = t * P R :=
  ⟨b R t, strong hR ht hu hv hm, scaled_fraction_eq hR ht hu.le⟩

end Stationary.Perturb
