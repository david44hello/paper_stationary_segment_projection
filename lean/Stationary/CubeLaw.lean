-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace Stationary.CubeLaw

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Real NNReal ENNReal

/-!
# Section 4 final enclosures

Definitions and numerical enclosures for the limiting constants of Section 4:
* `c = 1 / √(2π)` with `0.398942280 < c < 0.398942281`.
* `phiNeg2 = 1/2 - c * ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)` (also shown equal to `Phi (-2)`
  and `(gaussianReal 0 1).real (Iic (-2))`), enclosed via alternating Taylor partial sums truncated
  at `j = 24` (`Finset.range 25`) and `j = 25` (`Finset.range 26`).
* Exponential series enclosure through degree `25` (`Finset.range 26`) with geometric tail
  `x ^ 26 / (26! * (1 - x / 27))` for `0 ≤ x ≤ 2`, yielding `exp (2 * 0.80124) < 4.966` and the
  enclosure for `exp 2`.
* Numerical bounds `0.16810199 < M < 0.16810201`, `2.1942 < pStar < 2.1943`, and
  `0.80122 < beta < 0.80124`.
-/

/-! ## Definitions of the Section 4 constants -/

/-- Normalizing constant `c = 1 / √(2π)` of the standard normal density. -/
def c : ℝ := 1 / Real.sqrt (2 * Real.pi)

/-- Standard normal distribution function defined via the interval integral from `0`. -/
def Phi (z : ℝ) : ℝ := 1 / 2 + c * ∫ x in (0 : ℝ)..z, Real.exp (-x ^ 2 / 2)

/-- Standard normal tail `Φ(-2)`, defined as `1/2 - c * ∫ x in 0..2, exp (-x^2 / 2)`. -/
def phiNeg2 : ℝ := 1 / 2 - c * ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)

/-- Scaled normal tail `M = e^2 Φ(-2)`. -/
def M : ℝ := Real.exp 2 * phiNeg2

/-- Limiting probability `P = 1/2 + M` of the chord restriction `E ≥ 2G`. -/
def P : ℝ := 1 / 2 + M

/-- Limiting mean chord half-length `p_* = 1 + 2c / P`. -/
def pStar : ℝ := 1 + 2 * c / P

/-- Limiting horizontal covariance drift rate `β = (2 / √5) * (1 - 2 M (p_* - 1)) / P`. -/
def beta : ℝ := (2 / Real.sqrt 5) * ((1 - 2 * M * (pStar - 1)) / P)

theorem Phi_neg_two : Phi (-2) = phiNeg2 := by
  unfold Phi phiNeg2
  have hsymm :
      (∫ x in (0 : ℝ)..(-2 : ℝ), Real.exp (-x ^ 2 / 2)) =
        -∫ x in (0 : ℝ)..(2 : ℝ), Real.exp (-x ^ 2 / 2) := by
    rw [intervalIntegral.integral_symm (-2 : ℝ) 0]
    congr 1
    have h1 :
        (∫ x in (-2 : ℝ)..0, Real.exp (-x ^ 2 / 2)) =
          ∫ x in (-2 : ℝ)..0, Real.exp (-(-x) ^ 2 / 2) :=
      intervalIntegral.integral_congr fun x _ => by rw [neg_sq]
    have h2 :=
      intervalIntegral.integral_comp_neg (fun x : ℝ => Real.exp (-x ^ 2 / 2))
        (a := (-2 : ℝ)) (b := (0 : ℝ))
    rw [neg_zero, neg_neg] at h2
    exact h1.trans h2
  rw [hsymm]
  ring

theorem beta_eq : beta = 2 / Real.sqrt 5 * (1 - 2 * M * (pStar - 1)) / P := by
  unfold beta
  ring

/-! ## Series partial sums and tail terms -/

/-- Partial sum `∑ k ∈ range n, x^k / k!` of `exp x`. For `n = 26`, sums through degree `25`. -/
def expTaylorSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)

/-- Geometric-series tail bound `x^n / (n! * (1 - x / (n + 1)))` for `exp x` when `0 ≤ x < n + 1`. -/
def expTaylorTail (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / ((n.factorial : ℝ) * (1 - x / ((n : ℝ) + 1)))

/-- Partial sum `∑ j ∈ range n, (-1)^j * u^j / j!` of `exp (-u)`. -/
def altExpSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * u ^ j / (j.factorial : ℝ)

/-- `j`-th term `(-1)^j * 2^(j+1) / (j! * (2j + 1))` of the integrated Gaussian Taylor series. -/
def gaussSeriesTerm (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1))

/-- Partial sum `∑ j ∈ range n, (-1)^j * 2^(j+1) / (j! * (2j + 1))`.
`n = 25` truncates at `j = 24`; `n = 26` truncates at `j = 25`. -/
def gaussSeriesSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, gaussSeriesTerm j

/-- Truncated series approximation `1/2 - c * gaussSeriesSum n` to `Φ(-2)`. -/
def phiNeg2Trunc (n : ℕ) : ℝ := 1 / 2 - c * gaussSeriesSum n

/-! ## Bounds on `c = 1 / √(2π)` -/

theorem c_pos : 0 < c := by
  unfold c
  positivity

theorem c_sq : c ^ 2 = 1 / (2 * Real.pi) := by
  rw [c, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

theorem c_gt : 0.398942280 < c := by
  have hpi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq : (0.398942280 : ℝ) ^ 2 < c ^ 2 := by
    rw [c_sq, lt_div_iff₀ h2pi]
    linarith
  nlinarith [c_pos]

theorem c_lt : c < 0.398942281 := by
  have hpi : 3.14159265358979323846 < Real.pi := Real.pi_gt_d20
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq : c ^ 2 < (0.398942281 : ℝ) ^ 2 := by
    rw [c_sq, div_lt_iff₀ h2pi]
    linarith
  nlinarith [c_pos]

theorem c_bounds : 0.398942280 < c ∧ c < 0.398942281 := ⟨c_gt, c_lt⟩

/-! ## Exponential Taylor enclosure with geometric tail -/

theorem hasSum_exp_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem expTaylorSum_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    expTaylorSum n x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

theorem exp_sub_expTaylorSum_le {x : ℝ} {n : ℕ} (hx₀ : 0 ≤ x) (hx₁ : x < (n : ℝ) + 1) :
    Real.exp x - expTaylorSum n x ≤ expTaylorTail n x := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let r : ℝ := x / ((n : ℝ) + 1)
  have hr₀ : 0 ≤ r := div_nonneg hx₀ hn1.le
  have hr₁ : r < 1 := (div_lt_one hn1).mpr hx₁
  have hrem :
      HasSum (fun i : ℕ => x ^ (i + n) / ((i + n).factorial : ℝ))
        (Real.exp x - expTaylorSum n x) := by
    rw [hasSum_nat_add_iff (f := fun k : ℕ => x ^ k / (k.factorial : ℝ)) n,
      expTaylorSum, sub_add_cancel]
    exact hasSum_exp_div_factorial x
  have hgeom :
      HasSum (fun i : ℕ => (x ^ n / (n.factorial : ℝ)) * r ^ i)
        ((x ^ n / (n.factorial : ℝ)) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left (x ^ n / (n.factorial : ℝ))
  have hterm (i : ℕ) :
      x ^ (i + n) / ((i + n).factorial : ℝ) ≤ (x ^ n / (n.factorial : ℝ)) * r ^ i := by
    have hfac_nat : n.factorial * (n + 1) ^ i ≤ (n + i).factorial :=
      Nat.factorial_mul_pow_le_factorial
    have hfac : (n.factorial : ℝ) * ((n : ℝ) + 1) ^ i ≤ ((i + n).factorial : ℝ) := by
      rw [add_comm i n]
      exact_mod_cast hfac_nat
    have hnum : 0 ≤ x ^ n * x ^ i := by positivity
    have hden : 0 < (n.factorial : ℝ) * ((n : ℝ) + 1) ^ i := by positivity
    calc
      x ^ (i + n) / ((i + n).factorial : ℝ)
          = (x ^ n * x ^ i) / ((i + n).factorial : ℝ) := by rw [add_comm i n, pow_add]
      _ ≤ (x ^ n * x ^ i) / ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ i) :=
          div_le_div_of_nonneg_left hnum hden hfac
      _ = (x ^ n / (n.factorial : ℝ)) * r ^ i := by
          simp only [r, div_pow, mul_div_mul_comm]
  have hle :
      Real.exp x - expTaylorSum n x ≤ (x ^ n / (n.factorial : ℝ)) * (1 - r)⁻¹ :=
    le_of_tendsto_of_tendsto hrem.tendsto_sum_nat hgeom.tendsto_sum_nat
      (Eventually.of_forall fun m => Finset.sum_le_sum fun i _ => hterm i)
  refine hle.trans_eq ?_
  change (x ^ n / (n.factorial : ℝ)) * (1 - r)⁻¹ =
    x ^ n / ((n.factorial : ℝ) * (1 - r))
  rw [div_mul_eq_div_div, ← div_eq_mul_inv]

theorem exp_le_expTaylorSum_add_tail {x : ℝ} {n : ℕ} (hx₀ : 0 ≤ x) (hx₁ : x < (n : ℝ) + 1) :
    Real.exp x ≤ expTaylorSum n x + expTaylorTail n x := by
  linarith [exp_sub_expTaylorSum_le hx₀ hx₁]

/-- Degree-25 exponential series enclosure on `[0, 2]` with tail `x^26 / (26! * (1 - x / 27))`. -/
theorem exp_degree25_enclosure {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) :
    (∑ k ∈ Finset.range 26, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤
      (∑ k ∈ Finset.range 26, x ^ k / (k.factorial : ℝ)) +
        x ^ 26 / ((Nat.factorial 26 : ℝ) * (1 - x / 27)) := by
  refine ⟨expTaylorSum_le_exp hx₀ 26, ?_⟩
  have h := exp_le_expTaylorSum_add_tail (n := 26) hx₀ (by linarith : x < (26 : ℝ) + 1)
  simpa [expTaylorSum, expTaylorTail, (by norm_num : (26 : ℝ) + 1 = 27)] using h

theorem exp_two_enclosure :
    expTaylorSum 26 2 ≤ Real.exp 2 ∧
    Real.exp 2 ≤ expTaylorSum 26 2 + expTaylorTail 26 2 :=
  ⟨expTaylorSum_le_exp (by norm_num) 26,
    exp_le_expTaylorSum_add_tail (by norm_num) (by norm_num)⟩

/-- Elementary numerical bound `exp (2 * 0.80124) < 4.966` via the degree-25 Taylor estimate. -/
theorem exp_two_mul_bound : Real.exp (2 * 0.80124) < 4.966 := by
  have h := (exp_degree25_enclosure (x := 2 * 0.80124) (by norm_num) (by norm_num)).2
  refine h.trans_lt ?_
  norm_num

/-! ## Alternating exponential Taylor enclosure and Gaussian interval integral -/

theorem altExpSum_eq_neg_pow (n : ℕ) (u : ℝ) :
    altExpSum n u = ∑ j ∈ Finset.range n, (-u) ^ j / (j.factorial : ℝ) := by
  unfold altExpSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_eq_neg_one_mul u, mul_pow]

private lemma altExpSum_succ_at_zero (k : ℕ) : altExpSum (k + 1) 0 = 1 := by
  rw [altExpSum, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_altExpSum_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (altExpSum (k + 1)) (-altExpSum k t) t := by
  have hfun :
      altExpSum (k + 1) =
        fun s : ℝ =>
          (∑ i ∈ Finset.range k,
            (-1 : ℝ) ^ (i + 1) * s ^ (i + 1) / ((i + 1).factorial : ℝ)) + 1 := by
    ext s
    rw [altExpSum, Finset.sum_range_succ']
    simp
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun s : ℝ =>
          ∑ i ∈ Finset.range k,
            (-1 : ℝ) ^ (i + 1) * s ^ (i + 1) / ((i + 1).factorial : ℝ))
        (∑ i ∈ Finset.range k, -((-1 : ℝ) ^ i * t ^ i / (i.factorial : ℝ))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hp : HasDerivAt (fun s : ℝ => s ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t ^ i) t := by
      simpa using hasDerivAt_pow (i + 1) t
    have hm := (hp.const_mul ((-1 : ℝ) ^ (i + 1))).div_const (((i + 1).factorial : ℝ))
    convert hm using 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ)]
    have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simpa [altExpSum, Finset.sum_neg_distrib] using hsum.add_const (1 : ℝ)

/-- Every partial sum of `exp (-u)` on `u ≥ 0` alternates above and below `exp (-u)`. -/
theorem altExp_remainder_nonneg :
    ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → 0 ≤ (-1 : ℝ) ^ k * (Real.exp (-u) - altExpSum k u)
  | 0, u, _ => by
      simp [altExpSum, (Real.exp_pos (-u)).le]
  | k + 1, u, hu => by
      let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ (k + 1) * (Real.exp (-t) - altExpSum (k + 1) t)
      let g' : ℝ → ℝ := fun t => (-1 : ℝ) ^ k * (Real.exp (-t) - altExpSum k t)
      have hderiv (t : ℝ) : HasDerivAt g (g' t) t := by
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        have hsub := hexp.sub (hasDerivAt_altExpSum_succ k t)
        have hmul := hsub.const_mul ((-1 : ℝ) ^ (k + 1))
        convert hmul using 1
        simp only [g', pow_succ]
        ring
      have hcont : Continuous g :=
        continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
      have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.continuousOn
          (fun t _ => (hderiv t).hasDerivWithinAt)
          (fun t ht => altExp_remainder_nonneg k (mem_Ici.mp (interior_subset ht)))
      have hg0 : g 0 = 0 := by
        simp [g, altExpSum_succ_at_zero]
      have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
      rwa [hg0] at hle

theorem altExpSum_even_le_exp_neg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    altExpSum (2 * m) u ≤ Real.exp (-u) := by
  have h := altExp_remainder_nonneg (2 * m) hu
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  rw [hpow, one_mul, sub_nonneg] at h
  exact h

theorem exp_neg_le_altExpSum_odd (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ altExpSum (2 * m + 1) u := by
  have h := altExp_remainder_nonneg (2 * m + 1) hu
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hpow, neg_one_mul, neg_nonneg, sub_nonpos] at h
  exact h

@[fun_prop]
private lemma continuous_altExpSum_half_sq (n : ℕ) :
    Continuous (fun x : ℝ => altExpSum n (x ^ 2 / 2)) := by
  unfold altExpSum
  fun_prop

theorem integral_altExpSum_half_sq (n : ℕ) :
    (∫ x in (0 : ℝ)..2, altExpSum n (x ^ 2 / 2)) = gaussSeriesSum n := by
  unfold altExpSum gaussSeriesSum gaussSeriesTerm
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hrew :
        (fun x : ℝ => (-1 : ℝ) ^ j * (x ^ 2 / 2) ^ j / (j.factorial : ℝ)) =
          fun x : ℝ => ((-1 : ℝ) ^ j / ((2 : ℝ) ^ j * (j.factorial : ℝ))) * x ^ (2 * j) := by
      ext x
      rw [div_pow, ← pow_mul]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (2 * j + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
    have h2 : (2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) := by
      rw [two_mul, add_assoc, pow_add]
    have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    rw [h0, sub_zero, h2]
    push_cast
    field_simp
  · intro j _
    exact (by fun_prop : Continuous fun x : ℝ =>
      (-1 : ℝ) ^ j * (x ^ 2 / 2) ^ j / (j.factorial : ℝ)).intervalIntegrable 0 2

theorem gaussSeriesSum_even_le_integral (m : ℕ) :
    gaussSeriesSum (2 * m) ≤ ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2) := by
  rw [← integral_altExpSum_half_sq (2 * m)]
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
    ((continuous_altExpSum_half_sq (2 * m)).intervalIntegrable 0 2)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).intervalIntegrable 0 2) ?_
  intro x _
  simpa [neg_div] using altExpSum_even_le_exp_neg m (by positivity : 0 ≤ x ^ 2 / 2)

theorem integral_le_gaussSeriesSum_odd (m : ℕ) :
    (∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)) ≤ gaussSeriesSum (2 * m + 1) := by
  rw [← integral_altExpSum_half_sq (2 * m + 1)]
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).intervalIntegrable 0 2)
    ((continuous_altExpSum_half_sq (2 * m + 1)).intervalIntegrable 0 2) ?_
  intro x _
  simpa [neg_div] using exp_neg_le_altExpSum_odd m (by positivity : 0 ≤ x ^ 2 / 2)

/-- Strict alternating series enclosure for `∫_0^2 exp(-x^2/2) dx` at `j = 25` (`range 26`)
and `j = 24` (`range 25`). -/
theorem gaussIntegral_enclosure_24_25 :
    gaussSeriesSum 26 < (∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)) ∧
    (∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)) < gaussSeriesSum 25 := by
  constructor
  · refine lt_of_lt_of_le ?_ (gaussSeriesSum_even_le_integral 14)
    have hdiff : gaussSeriesSum 28 - gaussSeriesSum 26 =
        gaussSeriesTerm 26 + gaussSeriesTerm 27 := by
      simp only [gaussSeriesSum, Finset.sum_range_succ]
      ring
    have hpos : 0 < gaussSeriesTerm 26 + gaussSeriesTerm 27 := by
      norm_num [gaussSeriesTerm]
    linarith
  · refine lt_of_le_of_lt (integral_le_gaussSeriesSum_odd 13) ?_
    have hdiff : gaussSeriesSum 27 - gaussSeriesSum 25 =
        gaussSeriesTerm 25 + gaussSeriesTerm 26 := by
      simp only [gaussSeriesSum, Finset.sum_range_succ]
      ring
    have hneg : gaussSeriesTerm 25 + gaussSeriesTerm 26 < 0 := by
      norm_num [gaussSeriesTerm]
    linarith

/-- Taylor enclosures for `Φ(-2)` truncating the alternating series at `j = 24` (`range 25`)
for the lower bound and `j = 25` (`range 26`) for the upper bound. -/
theorem phiNeg2_taylor_enclosure :
    1 / 2 - c * (∑ j ∈ Finset.range 25,
        (-1 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1))) < phiNeg2 ∧
    phiNeg2 < 1 / 2 - c * (∑ j ∈ Finset.range 26,
        (-1 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1))) := by
  obtain ⟨hlo, hhi⟩ := gaussIntegral_enclosure_24_25
  have hc := c_pos
  unfold phiNeg2
  change 1 / 2 - c * gaussSeriesSum 25 < _ ∧ _ < 1 / 2 - c * gaussSeriesSum 26
  exact ⟨by nlinarith, by nlinarith⟩

theorem phiNeg2Trunc_enclosure :
    phiNeg2Trunc 25 < phiNeg2 ∧ phiNeg2 < phiNeg2Trunc 26 :=
  phiNeg2_taylor_enclosure

theorem phiNeg2_taylor_enclosure_le :
    1 / 2 - c * (∑ j ∈ Finset.range 25,
        (-1 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1))) ≤ phiNeg2 ∧
    phiNeg2 ≤ 1 / 2 - c * (∑ j ∈ Finset.range 26,
        (-1 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1))) :=
  ⟨phiNeg2_taylor_enclosure.1.le, phiNeg2_taylor_enclosure.2.le⟩

/-! ## Infinite series and `gaussianReal` representations of `Φ(-2)` -/

theorem abs_gaussSeriesSum_sub_integral_le (n : ℕ) :
    |gaussSeriesSum n - ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)| ≤
      (2 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * (2 * (n : ℝ) + 1)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hlo := gaussSeriesSum_even_le_integral m
    have hhi := integral_le_gaussSeriesSum_odd m
    have hstep : gaussSeriesSum (2 * m + 1) - gaussSeriesSum (2 * m) =
        (2 : ℝ) ^ (2 * m + 1) / (((2 * m).factorial : ℝ) * (2 * ((2 * m : ℕ) : ℝ) + 1)) := by
      rw [gaussSeriesSum, Finset.sum_range_succ, ← gaussSeriesSum]
      simp [gaussSeriesTerm, pow_mul]
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  · have hhi := integral_le_gaussSeriesSum_odd m
    have hlo : gaussSeriesSum (2 * m + 2) ≤ ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2) := by
      simpa [Nat.mul_add] using gaussSeriesSum_even_le_integral (m + 1)
    have hstep : gaussSeriesSum (2 * m + 1) - gaussSeriesSum (2 * m + 2) =
        (2 : ℝ) ^ (2 * m + 1 + 1) /
          (((2 * m + 1).factorial : ℝ) * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1)) := by
      have hsucc : gaussSeriesSum (2 * m + 2) =
          gaussSeriesSum (2 * m + 1) + gaussSeriesTerm (2 * m + 1) := by
        rw [gaussSeriesSum, Finset.sum_range_succ, ← gaussSeriesSum]
      rw [hsucc]
      simp only [gaussSeriesTerm, pow_add (-1 : ℝ), pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one]
      ring
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩

theorem hasSum_gaussSeriesTerm :
    HasSum gaussSeriesTerm (∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · change Tendsto gaussSeriesSum atTop (𝓝 (∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2)))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 2 * ((2 : ℝ) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 : ℝ)).const_mul 2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hbound := abs_gaussSeriesSum_sub_integral_le n
    have hle :
        (2 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * (2 * (n : ℝ) + 1)) ≤
          2 * ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
      have hden : (n.factorial : ℝ) * 1 ≤ (n.factorial : ℝ) * (2 * (n : ℝ) + 1) := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        (2 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * (2 * (n : ℝ) + 1))
            ≤ (2 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 2 * ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
            rw [pow_succ', mul_one, mul_div_assoc]
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    exact (hbound.trans hle).trans_lt hNn
  · refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (((hasSum_exp_div_factorial 2).summable).mul_left 2)
    rw [Real.norm_eq_abs, gaussSeriesTerm, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ) * (2 * (j : ℝ) + 1))]
    have hden : (j.factorial : ℝ) * 1 ≤ (j.factorial : ℝ) * (2 * (j : ℝ) + 1) := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1))
          ≤ (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * ((2 : ℝ) ^ j / (j.factorial : ℝ)) := by
          rw [pow_succ', mul_one, mul_div_assoc]

theorem phiNeg2_eq_tsum :
    phiNeg2 = 1 / 2 - c * ∑' j : ℕ,
      (-1 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (2 * (j : ℝ) + 1)) := by
  rw [phiNeg2, ← hasSum_gaussSeriesTerm.tsum_eq]
  rfl

theorem phiNeg2_eq_integral_Ioi :
    phiNeg2 = c * ∫ x in Ioi (2 : ℝ), Real.exp (-x ^ 2 / 2) := by
  have hint : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume := by
    simpa [neg_div, div_eq_inv_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
  have hhalf : c * (∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2)) = 1 / 2 := by
    have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
    have hcongr :
        (∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2)) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring_nf
    rw [hcongr, hg, c]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hpi]
    field_simp
  have hsplit :
      (∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2)) =
        (∫ x in Ioc (0 : ℝ) 2, Real.exp (-x ^ 2 / 2)) +
          ∫ x in Ioi (2 : ℝ), Real.exp (-x ^ 2 / 2) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
  rw [phiNeg2, ← hhalf, hsplit, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem phiNeg2_eq_gaussianReal_Iic :
    phiNeg2 = (gaussianReal 0 1).real (Iic (-2 : ℝ)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Iic (-2 : ℝ))]
  have hnn : 0 ≤ ∫ x in Iic (-2 : ℝ), gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Iic fun x _ => gaussianPDFReal_nonneg 0 1 x
  rw [ENNReal.toReal_ofReal hnn]
  have hpdf : (fun x : ℝ => gaussianPDFReal 0 1 x) = fun x : ℝ => c * Real.exp (-x ^ 2 / 2) := by
    ext x
    simp [gaussianPDFReal, c, one_div]
  rw [hpdf, integral_const_mul, phiNeg2_eq_integral_Ioi]
  congr 1
  have h1 :
      (∫ x in Ioi (2 : ℝ), Real.exp (-x ^ 2 / 2)) =
        ∫ x in Ioi (2 : ℝ), Real.exp (-(-x) ^ 2 / 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [neg_sq]
  exact h1.trans (integral_comp_neg_Ioi (2 : ℝ) (fun x : ℝ => Real.exp (-x ^ 2 / 2)))

theorem phiNeg2_eq_gaussianReal_Iio :
    phiNeg2 = (gaussianReal 0 1).real (Iio (-2 : ℝ)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [phiNeg2_eq_gaussianReal_Iic, measureReal_def, measureReal_def,
    measure_congr Iio_ae_eq_Iic.symm]

/-! ## Conditional algebraic bounds from integral and exponential enclosures -/

/-- Algebraic propagation from enclosures on `c`, `∫_0^2 exp(-x^2/2) dx`, and `exp 2` to the
Section 4 constants `M = e^2 Φ(-2)`, `p_* = 1 + 2c / P`, and `β`. -/
theorem bounds_of_integral_and_exp_enclosures
    {c' I e2 : ℝ}
    (hc_lo : 0.398942280 < c') (hc_hi : c' < 0.398942281)
    (hI_lo : gaussSeriesSum 26 < I) (hI_hi : I < gaussSeriesSum 25)
    (he_lo : expTaylorSum 26 2 ≤ e2) (he_hi : e2 ≤ expTaylorSum 26 2 + expTaylorTail 26 2) :
    let phi' := 1 / 2 - c' * I
    let M' := e2 * phi'
    let P' := 1 / 2 + M'
    let p' := 1 + 2 * c' / P'
    let beta' := (2 / Real.sqrt 5) * ((1 - 2 * M' * (p' - 1)) / P')
    (0.16810199 < M' ∧ M' < 0.16810201) ∧
    (2.1942 < p' ∧ p' < 2.1943) ∧
    (0.80122 < beta' ∧ beta' < 0.80124) := by
  dsimp only
  have hS26_pos : 0 < gaussSeriesSum 26 := by norm_num [gaussSeriesSum, gaussSeriesTerm]
  have hI_pos : 0 < I := hS26_pos.trans hI_lo
  have hc_pos : 0 < c' := (by norm_num : (0 : ℝ) < 0.398942280).trans hc_lo
  have hphi_lo : 1 / 2 - 0.398942281 * gaussSeriesSum 25 < 1 / 2 - c' * I := by
    have hmul : c' * I < 0.398942281 * gaussSeriesSum 25 :=
      mul_lt_mul'' hc_hi hI_hi hc_pos.le hI_pos.le
    linarith
  have hphi_hi : 1 / 2 - c' * I < 1 / 2 - 0.398942280 * gaussSeriesSum 26 := by
    have hmul : 0.398942280 * gaussSeriesSum 26 < c' * I :=
      mul_lt_mul'' hc_lo hI_lo (by norm_num) hS26_pos.le
    linarith
  have hphi_lo_pos : 0 < 1 / 2 - 0.398942281 * gaussSeriesSum 25 := by
    norm_num [gaussSeriesSum, gaussSeriesTerm]
  have he_lo_pos : 0 < expTaylorSum 26 2 := by norm_num [expTaylorSum]
  have hM_lo : 0.16810199 < e2 * (1 / 2 - c' * I) := by
    have h1 :
        expTaylorSum 26 2 * (1 / 2 - 0.398942281 * gaussSeriesSum 25) <
          e2 * (1 / 2 - c' * I) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos he_lo hphi_lo hphi_lo_pos.le
        (he_lo_pos.trans_le he_lo)
    have h2 :
        (0.16810199 : ℝ) <
          expTaylorSum 26 2 * (1 / 2 - 0.398942281 * gaussSeriesSum 25) := by
      norm_num [expTaylorSum, gaussSeriesSum, gaussSeriesTerm]
    exact h2.trans h1
  have hM_hi : e2 * (1 / 2 - c' * I) < 0.16810201 := by
    have hphi_pos : 0 < 1 / 2 - c' * I := hphi_lo_pos.trans hphi_lo
    have he_hi_pos : 0 < expTaylorSum 26 2 + expTaylorTail 26 2 := by
      norm_num [expTaylorSum, expTaylorTail]
    have h1 :
        e2 * (1 / 2 - c' * I) <
          (expTaylorSum 26 2 + expTaylorTail 26 2) *
            (1 / 2 - 0.398942280 * gaussSeriesSum 26) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos he_hi hphi_hi hphi_pos.le he_hi_pos
    have h2 :
        (expTaylorSum 26 2 + expTaylorTail 26 2) *
            (1 / 2 - 0.398942280 * gaussSeriesSum 26) <
          (0.16810201 : ℝ) := by
      norm_num [expTaylorSum, expTaylorTail, gaussSeriesSum, gaussSeriesTerm]
    exact h1.trans h2
  set M' : ℝ := e2 * (1 / 2 - c' * I)
  set P' : ℝ := 1 / 2 + M'
  set p' : ℝ := 1 + 2 * c' / P'
  have hP_lo : 0.66810199 < P' := by unfold P'; linarith
  have hP_hi : P' < 0.66810201 := by unfold P'; linarith
  have hP_pos : 0 < P' := (by norm_num : (0 : ℝ) < 0.66810199).trans hP_lo
  have hp_lo_tight : 2.194255 < p' := by
    unfold p'
    have hdiv : 1.194255 < 2 * c' / P' := by
      rw [lt_div_iff₀ hP_pos]
      linarith
    linarith
  have hp_hi_tight : p' < 2.194256 := by
    unfold p'
    have hdiv : 2 * c' / P' < 1.194256 := by
      rw [div_lt_iff₀ hP_pos]
      linarith
    linarith
  have hp_lo : 2.1942 < p' := (by norm_num : (2.1942 : ℝ) < 2.194255).trans hp_lo_tight
  have hp_hi : p' < 2.1943 := hp_hi_tight.trans (by norm_num : (2.194256 : ℝ) < 2.1943)
  have hnum_lo : 1 - 2 * 0.16810201 * 1.194256 < 1 - 2 * M' * (p' - 1) := by
    have hmul : 2 * M' * (p' - 1) < 2 * 0.16810201 * 1.194256 := by
      have hM_pos : 0 < 2 * M' := by linarith
      have hp1_pos : 0 < p' - 1 := by linarith
      exact mul_lt_mul'' (by linarith) (by linarith) hM_pos.le hp1_pos.le
    linarith
  have hnum_hi : 1 - 2 * M' * (p' - 1) < 1 - 2 * 0.16810199 * 1.194255 := by
    have hmul : 2 * 0.16810199 * 1.194255 < 2 * M' * (p' - 1) :=
      mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
    linarith
  have hquot_lo : 0.895800 < (1 - 2 * M' * (p' - 1)) / P' := by
    rw [lt_div_iff₀ hP_pos]
    linarith
  have hquot_hi : (1 - 2 * M' * (p' - 1)) / P' < 0.895802 := by
    rw [div_lt_iff₀ hP_pos]
    linarith
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hbeta_lo : 0.80122 < (2 / Real.sqrt 5) * ((1 - 2 * M' * (p' - 1)) / P') := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hs5]
    have hsq : (0.80122 * Real.sqrt 5) ^ 2 < (2 * 0.895800) ^ 2 := by
      rw [mul_pow, hs5_sq]
      norm_num
    have h1 : 0.80122 * Real.sqrt 5 < 2 * 0.895800 := by
      nlinarith [hs5]
    linarith
  have hbeta_hi : (2 / Real.sqrt 5) * ((1 - 2 * M' * (p' - 1)) / P') < 0.80124 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs5]
    have hsq : (2 * 0.895802) ^ 2 < (0.80124 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow 0.80124, hs5_sq]
      norm_num
    have h1 : 2 * 0.895802 < 0.80124 * Real.sqrt 5 := by
      nlinarith [hs5]
    linarith
  exact ⟨⟨hM_lo, hM_hi⟩, ⟨hp_lo, hp_hi⟩, ⟨hbeta_lo, hbeta_hi⟩⟩

/-! ## Unconditional numerical bounds on `M`, `P`, `pStar`, `beta` -/

/-- Master enclosure theorem for all Section 4 constants and `exp (2 * 0.80124) < 4.966`. -/
theorem section4_enclosures :
    (0.398942280 < c ∧ c < 0.398942281) ∧
    (0.16810199 < M ∧ M < 0.16810201) ∧
    (2.1942 < pStar ∧ pStar < 2.1943) ∧
    (0.80122 < beta ∧ beta < 0.80124) ∧
    Real.exp (2 * 0.80124) < 4.966 := by
  obtain ⟨hI_lo, hI_hi⟩ := gaussIntegral_enclosure_24_25
  obtain ⟨he_lo, he_hi⟩ := exp_two_enclosure
  obtain ⟨hM, hp, hbeta⟩ :=
    bounds_of_integral_and_exp_enclosures c_gt c_lt hI_lo hI_hi he_lo he_hi
  exact ⟨c_bounds, hM, hp, hbeta, exp_two_mul_bound⟩

theorem M_gt : 0.16810199 < M := section4_enclosures.2.1.1
theorem M_lt : M < 0.16810201 := section4_enclosures.2.1.2
theorem M_bounds : 0.16810199 < M ∧ M < 0.16810201 := section4_enclosures.2.1
theorem M_pos : 0 < M := (by norm_num : (0 : ℝ) < 0.16810199).trans M_gt

theorem phiNeg2_pos : 0 < phiNeg2 :=
  pos_of_mul_pos_right (M_pos.trans_eq rfl) (Real.exp_pos 2).le

theorem phiNeg2_lt_half : phiNeg2 < 1 / 2 := by
  obtain ⟨hlo, _⟩ := gaussIntegral_enclosure_24_25
  have hpos : 0 < ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2) :=
    (by norm_num [gaussSeriesSum, gaussSeriesTerm] : (0 : ℝ) < gaussSeriesSum 26).trans hlo
  have hmul : 0 < c * ∫ x in (0 : ℝ)..2, Real.exp (-x ^ 2 / 2) := mul_pos c_pos hpos
  unfold phiNeg2
  linarith

theorem P_gt : 0.66810199 < P := by unfold P; linarith [M_gt]
theorem P_lt : P < 0.66810201 := by unfold P; linarith [M_lt]
theorem P_bounds : 0.66810199 < P ∧ P < 0.66810201 := ⟨P_gt, P_lt⟩
theorem P_pos : 0 < P := (by norm_num : (0 : ℝ) < 0.66810199).trans P_gt

theorem pStar_gt : 2.1942 < pStar := section4_enclosures.2.2.1.1
theorem pStar_lt : pStar < 2.1943 := section4_enclosures.2.2.1.2
theorem pStar_bounds : 2.1942 < pStar ∧ pStar < 2.1943 := section4_enclosures.2.2.1

theorem beta_gt : 0.80122 < beta := section4_enclosures.2.2.2.1.1
theorem beta_lt : beta < 0.80124 := section4_enclosures.2.2.2.1.2
theorem beta_bounds : 0.80122 < beta ∧ beta < 0.80124 := section4_enclosures.2.2.2.1

end Stationary.CubeLaw
