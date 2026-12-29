-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.PerturbMoments

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Perturb
open Facet Chord.Geometry
variable {h : ℕ} {R : Rows h}

open Chord.Forward
variable {s t : ℝ}

/-- Covariance on the uniform base with the unextended radius. -/
def cross (R : Rows h) (f : Vec h → ℝ) :=
  avg (B R) (fun x => W R x * f x) - P R * avg (B R) f

/-- Squared standardized midpoint, the third statistic squared. -/
def midSq (R : Rows h) (x : Vec h) := 3 * m R x ^ 2 / ((h : ℝ)+1)

theorem midSq_triple (R : Rows h) (x : Vec h) : midSq R x = (triple R x).2.2 ^ 2 := by
  simp only [midSq, triple, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 / ((h : ℝ)+1))]
  ring

@[fun_prop] theorem cont_midSq (R : Rows h) : Continuous (midSq R) := by
  unfold midSq
  fun_prop

@[fun_prop] theorem cont_normSq : Continuous (normSq : Vec h → ℝ) :=
  continuous_id.dotProduct continuous_id

theorem avg_density_mul (hR : Facet.Frame R) (t : ℝ) {f : Vec h → ℝ} (hf : Continuous f) :
    avg (B R) (fun x => density R t x * f x) =
      avg (B R) f + t / Real.sqrt ((h : ℝ)+1) * cross R f := by
  have he (x : Vec h) : density R t x * f x =
      f x + t / Real.sqrt ((h : ℝ)+1) * (W R x * f x - P R * f x) := by
    unfold density
    ring
  simp_rw [he]
  rw [avg_add_B hR hf (by fun_prop), avg_mul, avg_sub_B hR (by fun_prop) (by fun_prop),
    avg_mul (B R) (P R)]
  rfl

theorem density_nonneg (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) {x : Vec h} (hx : x ∈ B R) :
    0 ≤ density R t x := by
  have hb := (b_nonneg_iff hR ht).mpr hu
  rw [← weight_b R ht]
  exact div_nonneg (add_nonneg hx.2 hb) (add_nonneg (P_pos hR).le hb)

theorem avg_horizontal_b (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) {f : Vec h → ℝ} (hf : Continuous f) :
    avg ((F hR).K (b R t)) (fun z => f (proj h z)) =
      avg (B R) (fun x => density R t x * f x) := by
  rw [avg_horizontal hR ((b_nonneg_iff hR ht).mpr hu) hf, weight_b R ht]

theorem det_cov_B (hR : Facet.Frame R) :
    (cov (B R)).det = (avg (B R) normSq / h)^h := by
  rw [cov_B hR, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- A horizontal scale factor determines the entire determinant ratio. -/
theorem ratio_of_scale (hR : Facet.Frame R) (hs : 0 ≤ s) {a : ℝ}
    (ha : avg (B R) (fun x => weight R s x * normSq x) = a * avg (B R) normSq) :
    (F hR).ratio s = a^h * (3 * cov ((F hR).K s) 0 0 / (P R + s)^2) := by
  have hd : (cov ((F hR).K s)).det =
      cov ((F hR).K s) 0 0 * (a^h * (cov (B R)).det) := by
    rw [det_cov_K hR hs, ha, mul_div_assoc, mul_pow, det_cov_B hR]
  have hB := body_B hR
  have hp := P_pos hR
  have hdet := hB.cov_posDef.det_pos
  have hv := hB.vol_pos
  rw [Family.ratio, Family.value, F_B, iso, iso, volume_K hR hs, hd, pow_succ]
  field_simp
  ring

theorem horizontal_scale (hR : Facet.Frame R) (ht : 0 < t) :
    avg (B R) (fun x => weight R (b R t) x * normSq x) =
      (1 + t / Real.sqrt ((h : ℝ)+1) * cross R normSq / avg (B R) normSq) *
        avg (B R) normSq := by
  rw [weight_b R ht, avg_density_mul hR t cont_normSq]
  by_cases hh : h = 0
  · subst h
    simp [cross, normSq, dotProduct, avg]
  · rw [add_mul, one_mul, div_mul_cancel₀ _ (avg_normSq_pos hR (Nat.pos_of_ne_zero hh)).ne']

/-- The factor from the vertical second moment after volume normalization. -/
theorem vertical_factor (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    3 * cov ((F hR).K (b R t)) 0 0 / (P R + b R t)^2 =
      avg (B R) (fun x => density R t x ^ 3) +
        t^2 * avg (B R) (fun x => midSq R x * density R t x) := by
  have hs := (b_nonneg_iff hR ht).mpr hu
  have hn : 0 < Real.sqrt ((h : ℝ)+1) := by positivity
  have hmean : P R + b R t = Real.sqrt ((h : ℝ)+1) / t := by
    rw [b, add_sub_cancel]
  have he (x : Vec h) :
      3 / (P R + b R t)^2 *
          (weight R (b R t) x * (m R x ^ 2 + (W R x + b R t)^2 / 3)) =
        density R t x ^ 3 + t^2 * (midSq R x * density R t x) := by
    rw [← weight_b R ht]
    unfold weight midSq
    rw [hmean, div_pow, Real.sq_sqrt (by positivity)]
    generalize W R x + b R t = r
    have heq := Real.sq_sqrt (show 0 ≤ (h : ℝ)+1 by positivity)
    field_simp
    rw [heq]
    ring
  rw [cov_vertical hR hs, ← div_mul_eq_mul_div, ← avg_mul, ← avg_mul (B R) (t^2)]
  simp_rw [he]
  exact avg_add_B hR (by fun_prop) (by fun_prop)

/-- Equation (4.1), with numerator covariance and mean squared radius on the actual base. -/
theorem ratio_upper (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    (F hR).ratio (b R t) =
      (1 + t / Real.sqrt ((h : ℝ)+1) * cross R normSq / avg (B R) normSq)^h *
      (avg (B R) (fun x => density R t x ^ 3) +
        t^2 * avg (B R) (fun x => midSq R x * density R t x)) := by
  rw [ratio_of_scale hR ((b_nonneg_iff hR ht).mpr hu) (horizontal_scale hR ht),
    vertical_factor hR ht hu]


/-- Radius is n/3 times (1 + zScale * Z). -/
def zScale (h : ℕ) := 2 / Real.sqrt 5 / Real.sqrt ((h : ℝ)+1)

def beta (R : Rows h) :=
  -(2 / Real.sqrt 5) * cross R Z / (1 + zScale h * avg (B R) Z)

theorem normSq_Z (x : Vec h) :
    normSq x = ((h : ℝ)+1) / 3 * (1 + zScale h * Z x) := by
  have hn : 0 < (h : ℝ)+1 := by positivity
  unfold Z zScale
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    show Real.sqrt 4 = 2 by norm_num]
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

theorem mean_normSq (hR : Facet.Frame R) :
    avg (B R) normSq = ((h : ℝ)+1) / 3 * (1 + zScale h * avg (B R) Z) := by
  have he : (normSq : Vec h → ℝ) =
      fun x => ((h : ℝ)+1) / 3 * (1 + zScale h * Z x) := funext normSq_Z
  rw [he, avg_mul, avg_add_B hR continuous_const (by fun_prop), avg_const (body_B hR), avg_mul]

theorem mean_Z_pos (hR : Facet.Frame R) (hh : 0 < h) :
    0 < 1 + zScale h * avg (B R) Z := by
  have he := avg_normSq_pos hR hh
  rw [mean_normSq hR] at he
  exact pos_of_mul_pos_right he (by positivity)

theorem cross_normSq (hR : Facet.Frame R) :
    cross R normSq = ((h : ℝ)+1) / 3 * (zScale h * cross R Z) := by
  have he (x : Vec h) : W R x * normSq x =
      ((h : ℝ)+1) / 3 * (W R x + zScale h * (W R x * Z x)) := by
    rw [normSq_Z x]
    ring
  unfold cross
  simp_rw [he]
  rw [avg_mul, avg_add_B hR (cont_W R) (by fun_prop), avg_mul, mean_normSq hR]
  unfold P
  ring

theorem horizontal_factor (hR : Facet.Frame R) (t : ℝ) :
    1 + t / Real.sqrt ((h : ℝ)+1) * cross R normSq / avg (B R) normSq =
      1 - beta R * t / ((h : ℝ)+1) := by
  rw [cross_normSq hR, mean_normSq hR, ← mul_assoc, mul_comm (t / _) (_ / 3),
    mul_assoc, mul_div_mul_left _ _ (by positivity : ((h : ℝ)+1)/3 ≠ 0)]
  have he : t / Real.sqrt ((h : ℝ)+1) * zScale h =
      (2 / Real.sqrt 5) * t / ((h : ℝ)+1) := by
    unfold zScale
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [← mul_assoc, he]
  unfold beta
  ring

/-- The same ratio written using only W, Z, and the standardized midpoint. -/
theorem ratio_eq (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    (F hR).ratio (b R t) =
      (1 - beta R * t / ((h : ℝ)+1))^h *
      (avg (B R) (fun x => density R t x ^ 3) +
        t^2 * avg (B R) (fun x => midSq R x * density R t x)) := by
  rw [ratio_upper hR ht hu, horizontal_factor hR]

end Stationary.Perturb
