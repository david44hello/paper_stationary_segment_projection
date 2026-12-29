-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# One extra generator, after normalization of the maximal minors

The input to the algebra is the first sum in (6.2). All formulas allow zero
coordinates. The length parameter enters only through the final change of variable.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Stationary.One

variable {n : ℕ}

/-- The normalized minor sum in (6.2). -/
def minorSum (p : Fin n → ℝ) : ℝ :=
  ∑ i, p i ^ 2 * ∏ j ∈ univ.erase i, (1 + 2 * p j)

/-- Separating the first omitted column uses no division by a coordinate. -/
theorem minorSum_cons (x : ℝ) (q : Fin n → ℝ) :
    minorSum (Fin.cons x q) =
      x ^ 2 * (∏ i, (1 + 2 * q i)) + (1 + 2 * x) * minorSum q := by
  have h0 (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero _).symm
  simp [minorSum, h0, ← filter_ne', prod_filter, Fin.sum_univ_succ, Fin.prod_univ_succ, mul_sum,
    mul_left_comm]

/-- The elementary symmetric polynomial of degree `k`, evaluated at `p`. -/
def elem (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ powersetCard k univ, ∏ i ∈ t, p i

/-- The coefficient in (6.2), used for `k ≥ 3`. -/
def c (k : ℕ) : ℝ := ((k : ℝ) - 2) * 2 ^ (k - 2)

@[simp] theorem elem_zero (p : Fin n → ℝ) : elem p 0 = 1 := by
  simp [elem]

@[simp] theorem elem_one (p : Fin n → ℝ) : elem p 1 = ∑ i, p i := by
  simp [elem, powersetCard_one]

theorem elem_eq_zero (p : Fin n → ℝ) {k : ℕ} (hk : n < k) : elem p k = 0 := by
  unfold elem
  rw [powersetCard_eq_empty.mpr (by simpa using hk), sum_empty]

theorem elem_nonneg {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ) : 0 ≤ elem q k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hq i

theorem elem_smul (q : Fin n → ℝ) (s : ℝ) (k : ℕ) :
    elem (s • q) k = s ^ k * elem q k := by
  unfold elem
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const,
    (mem_powersetCard.mp ht).2]

theorem elem_cons (x : ℝ) (q : Fin n → ℝ) (k : ℕ) :
    elem (Fin.cons x q) (k + 1) = elem q (k + 1) + x * elem q k := by
  have hu : (univ : Finset (Fin (n + 1))).val.map (Fin.cons x q) =
      x ::ₘ (univ : Finset (Fin n)).val.map q := by
    rw [Fin.univ_succ]
    simp [Function.comp_def]
  unfold elem
  rw [← esymm_map_val, ← esymm_map_val, ← esymm_map_val, hu]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
    Multiset.sum_map_mul_left]

/-- Group the terms of the generating product by subset size. -/
theorem generating_product (p : Fin n → ℝ) (z : ℝ) :
    ∏ i, (1 + z * p i) = ∑ k ∈ range (n + 3), z ^ k * elem p k := by
  rw [prod_one_add, sum_powerset, card_univ, Fintype.card_fin]
  have hz (k : ℕ) : (∑ t ∈ powersetCard k univ, ∏ i ∈ t, z * p i) =
      z ^ k * elem p k := elem_smul p z k
  simp_rw [hz]
  apply sum_subset (range_mono (by omega))
  intro k hk h
  rw [elem_eq_zero p (by simp only [mem_range] at h; omega), mul_zero]

/-- Evaluate the derivative of the generating product in two ways. -/
theorem generating_derivative (p : Fin n → ℝ) (z : ℝ) :
    (∑ i, (∏ j ∈ univ.erase i, (1 + z * p j)) * p i) =
      ∑ k ∈ range (n + 3), (k : ℝ) * z ^ (k - 1) * elem p k := by
  have hprod : HasDerivAt (fun x : ℝ => ∏ i, (1 + x * p i))
      (∑ i, (∏ j ∈ univ.erase i, (1 + z * p j)) * p i) z := by
    have hi (i : Fin n) : HasDerivAt (fun x : ℝ => 1 + x * p i) (p i) z := by
      simpa using ((hasDerivAt_id' z).mul_const (p i)).const_add 1
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hi i))
  simp_rw [generating_product] at hprod
  exact hprod.unique (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k z).mul_const (elem p k))

theorem twice_minorSum {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    2 * minorSum p = (∏ i, (1 + 2 * p i)) -
      ∑ i, (∏ j ∈ univ.erase i, (1 + 2 * p j)) * p i := by
  have h : ∑ i, p i * (∏ j, (1 + 2 * p j)) = ∏ j, (1 + 2 * p j) := by
    rw [← sum_mul, hp, one_mul]
  unfold minorSum
  rw [← h, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ (fun j => 1 + 2 * p j) (mem_univ i)]
  ring


theorem c_shift (k : ℕ) : c (k + 3) = ((k : ℝ) + 1) * 2 ^ (k + 1) := by
  unfold c
  rw [show k + 3 - 2 = k + 1 by omega]
  push_cast
  ring

theorem c_pos (k : ℕ) : 0 < c (k + 3) := by
  rw [c_shift]
  positivity

/-- The second equality in (6.2), with zero padding above the dimension. -/
theorem minorSum_eq_range {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    minorSum p = 1 - ∑ k ∈ range n, c (k + 3) * elem p (k + 3) := by
  have h := twice_minorSum hp
  rw [generating_product, generating_derivative, ← sum_sub_distrib,
    sum_range_succ', sum_range_succ', sum_range_succ'] at h
  have htail :
      (∑ k ∈ range n, ((2 : ℝ) ^ (k + 3) * elem p (k + 3) -
        ((k + 3 : ℕ) : ℝ) * 2 ^ (k + 3 - 1) * elem p (k + 3))) =
        -2 * ∑ k ∈ range n, c (k + 3) * elem p (k + 3) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [c_shift, show k + 3 - 1 = k + 2 by omega]
    push_cast
    ring
  rw [htail, elem_zero, elem_one, hp] at h
  norm_num at h
  linarith

/-- The second equality in (6.2) with the exact range of degrees. -/
theorem minorSum_eq {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    minorSum p = 1 - ∑ k ∈ Icc 3 n, c k * elem p k := by
  rw [minorSum_eq_range hp]
  have h : (∑ k ∈ Icc 3 n, c k * elem p k) =
      ∑ k ∈ Ico 3 (n + 3), c k * elem p k := by
    refine sum_subset ?_ ?_
    · intro k hk
      simp only [mem_Icc, mem_Ico] at *
      omega
    · intro k hk hk'
      simp only [mem_Icc, mem_Ico] at *
      rw [elem_eq_zero p (by omega), mul_zero]
  rw [h, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [Nat.add_comm 3]

/-! ## A coefficient inequality, including the equality case -/

/-- The gap between multiplication by the coordinate sum and the contribution
from distinct indices. -/
def gap (q : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i, q i) * elem q k - ((k : ℝ) + 1) * elem q (k + 1)

@[simp] theorem gap_zero (q : Fin n → ℝ) : gap q 0 = 0 := by
  simp [gap]

theorem gap_cons (x : ℝ) (q : Fin n → ℝ) (k : ℕ) :
    gap (Fin.cons x q) (k + 1) =
      gap q (k + 1) + x * gap q k + x ^ 2 * elem q k := by
  simp only [gap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, elem_cons, Nat.cast_add,
    Nat.cast_one]
  ring

theorem gap_bounds {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ) :
    0 ≤ gap q k ∧ (0 < k → 0 < elem q k → 0 < gap q k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have he (l : ℕ) := elem_eq_zero q (Nat.succ_pos l)
      simp [gap, he]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      let r : Fin n → ℝ := Fin.tail q
      have hr : ∀ i, 0 ≤ r i := fun i => hq i.succ
      have h0 := hq 0
      have h1 := ih hr (k + 1)
      have h2 := mul_nonneg h0 (ih hr k).1
      have h3 := mul_nonneg (sq_nonneg (q 0)) (elem_nonneg hr k)
      rw [← Fin.cons_self_tail q, gap_cons, elem_cons]
      refine ⟨add_nonneg (add_nonneg h1.1 h2) h3, fun _ h => ?_⟩
      rcases lt_or_ge 0 (elem r (k + 1)) with ht | ht
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (h1.2 (Nat.succ_pos _) ht) h2) h3
      · have hm : 0 < q 0 * elem r k := by
          change 0 < elem r (k + 1) + q 0 * elem r k at h
          linarith
        have hx := pos_of_mul_pos_left hm (elem_nonneg hr k)
        refine add_pos_of_nonneg_of_pos (add_nonneg h1.1 h2) ?_
        rw [sq, mul_assoc]
        exact mul_pos hx hm

theorem mul_elem_le {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (k : ℕ) : ((k : ℝ) + 1) * elem q (k + 1) ≤ elem q k := by
  have h := (gap_bounds hq k).1
  rwa [gap, hs, one_mul, sub_nonneg] at h

theorem mul_elem_lt {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {k : ℕ} (hk : 0 < k) (he : 0 < elem q k) :
    ((k : ℝ) + 1) * elem q (k + 1) < elem q k := by
  have h := (gap_bounds hq k).2 hk he
  rwa [gap, hs, one_mul, sub_pos] at h

/-- Two distinct positive coordinates are necessary and sufficient. -/
theorem elem_two_pos_iff {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) :
    0 < elem q 2 ↔ ∃ i j, i ≠ j ∧ 0 < q i ∧ 0 < q j := by
  unfold elem
  constructor
  · intro h
    rw [sum_pos_iff_of_nonneg (fun t _ => prod_nonneg fun l _ => hq l)] at h
    obtain ⟨t, ht, hp⟩ := h
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    rw [prod_pair hij] at hp
    exact ⟨i, j, hij, pos_of_mul_pos_left hp (hq j), pos_of_mul_pos_right hp (hq i)⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine sum_pos' (fun t _ => prod_nonneg fun l _ => hq l) ⟨{i, j}, ?_, ?_⟩
    · simp [mem_powersetCard, hij]
    · rw [prod_pair hij]
      exact mul_pos hi hj


/-! ## Variation in the normalized parameter -/

/-- The normalized maximal minors, with the varied column omitted first. -/
def p (q : Fin n → ℝ) (s : ℝ) : Fin (n + 1) → ℝ := Fin.cons (1 - s) (s • q)

theorem sum_p {q : Fin n → ℝ} (hs : ∑ i, q i = 1) (s : ℝ) : ∑ i, p q s i = 1 := by
  simp only [p, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
    smul_eq_mul, ← mul_sum, hs]
  ring

theorem elem_p (q : Fin n → ℝ) (s : ℝ) (k : ℕ) :
    elem (p q s) (k + 1) =
      s ^ (k + 1) * elem q (k + 1) + (1 - s) * s ^ k * elem q k := by
  rw [p, elem_cons, elem_smul, elem_smul, mul_assoc (1 - s)]

/-- Normalized determinant as a function of `s`. -/
def value (q : Fin n → ℝ) (s : ℝ) : ℝ := minorSum (p q s)

def deficit (q : Fin n → ℝ) (s : ℝ) : ℝ := 1 - value q s

theorem deficit_eq {q : Fin n → ℝ} (hs : ∑ i, q i = 1) (s : ℝ) :
    deficit q s = ∑ k ∈ range n, c (k + 3) *
      (s ^ (k + 3) * elem q (k + 3) + (1 - s) * s ^ (k + 2) * elem q (k + 2)) := by
  rw [deficit, value, minorSum_eq_range (sum_p hs s), sub_sub_cancel, sum_range_succ,
    elem_eq_zero (p q s) (by omega : n + 1 < n + 3), mul_zero, add_zero]
  exact sum_congr rfl fun k _ => congrArg (c (k + 3) * ·) (elem_p q s (k + 2))

@[simp] theorem value_zero (q : Fin n → ℝ) : value q 0 = 1 := by
  rw [value, p, minorSum_cons]
  simp [minorSum]

@[simp] theorem value_one (q : Fin n → ℝ) : value q 1 = minorSum q := by
  rw [value, p, minorSum_cons]
  simp

theorem elem_eq_zero_of_two {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : elem q 2 = 0) (k : ℕ) : elem q (k + 2) = 0 := by
  induction k with
  | zero => exact he
  | succ k ih =>
    have h := mul_elem_le hq hs (k + 2)
    rw [ih] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (elem_nonneg hq _)

/-- The degenerate support case of the proposition. -/
theorem value_constant {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : elem q 2 = 0) : value q = fun _ => 1 := by
  funext s
  have h := deficit_eq hs s
  have hz (k : ℕ) : elem q (k + 3) = 0 := elem_eq_zero_of_two hq hs he (k + 1)
  simp [deficit, hz, elem_eq_zero_of_two hq hs he] at h
  linarith

/-- Coefficient of degree `k + 3` in the deficit. -/
def coeff (q : Fin n → ℝ) (k : ℕ) : ℝ :=
  (c (k + 3) + c (k + 4)) * elem q (k + 3) - c (k + 3) * elem q (k + 2)

/-- Collect equal powers of `s`, isolating the quadratic term. -/
theorem deficit_polynomial {q : Fin n → ℝ} (hs : ∑ i, q i = 1) (s : ℝ) :
    deficit q s = 2 * elem q 2 * s ^ 2 +
      ∑ k ∈ range n, coeff q k * s ^ (k + 3) := by
  let f := fun k : ℕ => c (k + 3) * s ^ (k + 2) * elem q (k + 2)
  have hf : (∑ k ∈ range n, f k) =
      2 * elem q 2 * s ^ 2 + ∑ k ∈ range n, f (k + 1) := by
    have h := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
    have hn : f n = 0 := by simp [f, elem_eq_zero q (by omega : n < n + 2)]
    have h0 : f 0 = 2 * elem q 2 * s ^ 2 := by norm_num [f, c]; ring
    rw [hn, add_zero, h0, add_comm _ (2 * elem q 2 * s ^ 2)] at h
    exact h
  rw [deficit_eq hs]
  calc
    _ = (∑ k ∈ range n, f k) + ∑ k ∈ range n,
        c (k + 3) * (elem q (k + 3) - elem q (k + 2)) * s ^ (k + 3) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      dsimp [f]
      ring
    _ = _ := by
      rw [hf, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      dsimp [f, coeff]
      ring

theorem c_bound (k : ℕ) :
    c (k + 4) + c (k + 5) ≤ c (k + 4) * ((k : ℝ) + 4) := by
  have h : 0 ≤ ((k : ℝ) ^ 2 + 3 * k) * 2 ^ (k + 2) := by positivity
  rw [c_shift (k + 1), c_shift (k + 2)]
  push_cast
  simp only [pow_add] at h ⊢
  linarith only [h]

/-- Every coefficient of degree at least four is nonpositive. -/
theorem coeff_nonpos {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (k : ℕ) : coeff q (k + 1) ≤ 0 := by
  have h : ((k : ℝ) + 4) * elem q (k + 4) ≤ elem q (k + 3) := by
    have h := mul_elem_le hq hs (k + 3)
    push_cast at h
    convert h using 2
    ring
  apply sub_nonpos.mpr
  calc
    _ ≤ c (k + 4) * ((k : ℝ) + 4) * elem q (k + 4) :=
      mul_le_mul_of_nonneg_right (c_bound k) (elem_nonneg hq _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (c_pos (k + 1)).le

/-! ## Derivative and the unique change of sign -/

/-- Polynomial extension of `D'(s) / s` through the origin. -/
def factor (q : Fin n → ℝ) (s : ℝ) : ℝ :=
  4 * elem q 2 + ∑ k ∈ range n, coeff q k * ((k : ℝ) + 3) * s ^ (k + 1)

theorem factor_continuous (q : Fin n → ℝ) : Continuous (factor q) := by
  unfold factor
  fun_prop

@[simp] theorem factor_zero (q : Fin n → ℝ) : factor q 0 = 4 * elem q 2 := by
  simp [factor]

theorem deficit_hasDerivAt {q : Fin n → ℝ} (hs : ∑ i, q i = 1) (s : ℝ) :
    HasDerivAt (deficit q) (s * factor q s) s := by
  rw [funext (deficit_polynomial hs)]
  have h := ((hasDerivAt_pow 2 s).const_mul (2 * elem q 2)).add
    (HasDerivAt.fun_sum (u := range n) fun k _ =>
      (hasDerivAt_pow (k + 3) s).const_mul (coeff q k))
  convert h using 1
  unfold factor
  rw [mul_add, mul_sum]
  congr 1
  · norm_num
    ring
  · refine sum_congr rfl fun k _ => ?_
    rw [show k + 3 - 1 = k + 2 by omega]
    push_cast
    ring

theorem value_hasDerivAt {q : Fin n → ℝ} (hs : ∑ i, q i = 1) (s : ℝ) :
    HasDerivAt (value q) (-(s * factor q s)) s := by
  simpa [deficit] using (deficit_hasDerivAt hs s).const_sub 1

theorem value_continuous (q : Fin n → ℝ) : Continuous (value q) := by
  unfold value p
  simp_rw [minorSum_cons]
  simp only [minorSum, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- Endpoint derivative before collecting powers. -/
theorem deficit_deriv_one {q : Fin n → ℝ} (hs : ∑ i, q i = 1) :
    deriv (deficit q) 1 = ∑ k ∈ range n, c (k + 3) *
      (((k : ℝ) + 3) * elem q (k + 3) - elem q (k + 2)) := by
  rw [funext (deficit_eq hs)]
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum fun k _ => ?_
  apply HasDerivAt.const_mul
  have h := ((hasDerivAt_pow (k + 3) (1 : ℝ)).mul_const (elem q (k + 3))).add
    ((((hasDerivAt_id' (1 : ℝ)).const_sub 1).mul (hasDerivAt_pow (k + 2) 1)).mul_const
      (elem q (k + 2)))
  simpa [sub_eq_add_neg] using! h

theorem deficit_deriv_one_neg {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) : deriv (deficit q) 1 < 0 := by
  rw [deficit_deriv_one hs]
  refine sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (c_pos k).le
    (sub_nonpos.mpr ?_)) ⟨0, ?_, ?_⟩
  · simpa [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using mul_elem_le hq hs (k + 2)
  · apply mem_range.mpr
    by_contra! hn
    exact he.ne' (elem_eq_zero q (by omega))
  · refine mul_neg_of_pos_of_neg (c_pos 0) (sub_neg.mpr ?_)
    norm_num
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using mul_elem_lt hq hs (by decide : 0 < 2) he

theorem factor_div (q : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    factor q s / s = 4 * elem q 2 / s +
      ∑ k ∈ range n, coeff q k * ((k : ℝ) + 3) * s ^ k := by
  rw [factor, add_div, sum_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hs.ne']

theorem factor_div_strictAntiOn {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) :
    StrictAntiOn (fun s => factor q s / s) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  dsimp only
  rw [factor_div q hx, factor_div q hy]
  apply add_lt_add_of_lt_of_le (div_lt_div_of_pos_left (by positivity) hx hxy)
  refine sum_le_sum fun k _ => ?_
  cases k with
  | zero => simp
  | succ k =>
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.le hxy.le _)
      (mul_nonpos_of_nonpos_of_nonneg (coeff_nonpos hq hs k) (by positivity))

/-- The normalized derivative in the last paragraph of Section 6. -/
theorem deficit_deriv_div_strictAntiOn {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) :
    StrictAntiOn (fun s => deriv (deficit q) s / s ^ 2) (Set.Ioi 0) := by
  have h (s : ℝ) (hpos : 0 < s) : deriv (deficit q) s / s ^ 2 = factor q s / s := by
    rw [(deficit_hasDerivAt hs s).deriv, sq, mul_div_mul_left _ _ hpos.ne']
  intro x hx y hy hxy
  dsimp only
  rw [h x hx, h y hy]
  exact factor_div_strictAntiOn hq hs he hx hy hxy

theorem exists_factor_zero {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, factor q s = 0 := by
  have h0 : 0 < factor q 0 := by rw [factor_zero]; positivity
  have h1 := deficit_deriv_one_neg hq hs he
  rw [(deficit_hasDerivAt hs 1).deriv, one_mul] at h1
  exact intermediate_value_Ioo' zero_le_one (factor_continuous q).continuousOn ⟨h1, h0⟩

/-- A stationary point with strict derivative signs on the entire positive
half-line. Use `unique` and `strictMin` for its uniqueness and global minimality. -/
structure StationaryMinimum (f : ℝ → ℝ) (x : ℝ) : Prop where
  pos : 0 < x
  hasDerivAt : HasDerivAt f 0 x
  deriv_neg : ∀ t, 0 < t → t < x → deriv f t < 0
  deriv_pos : ∀ t, x < t → 0 < deriv f t

namespace StationaryMinimum

variable {f : ℝ → ℝ} {x t : ℝ}

theorem stationary (h : StationaryMinimum f x) : deriv f x = 0 :=
  h.hasDerivAt.deriv

theorem unique (h : StationaryMinimum f x) (ht : 0 < t) (hd : deriv f t = 0) : t = x := by
  rcases lt_trichotomy t x with hlt | heq | hgt
  · exact ((h.deriv_neg t ht hlt).ne hd).elim
  · exact heq
  · exact ((h.deriv_pos t hgt).ne' hd).elim

theorem existsUnique (h : StationaryMinimum f x) : ∃! t, 0 < t ∧ deriv f t = 0 :=
  ⟨x, ⟨h.pos, h.stationary⟩, fun _ ht => h.unique ht.1 ht.2⟩

theorem continuousAt (h : StationaryMinimum f x) (ht : 0 < t) : ContinuousAt f t := by
  rcases lt_trichotomy t x with hlt | rfl | hgt
  · exact (differentiableAt_of_deriv_ne_zero (h.deriv_neg t ht hlt).ne).continuousAt
  · exact h.hasDerivAt.continuousAt
  · exact (differentiableAt_of_deriv_ne_zero (h.deriv_pos t hgt).ne').continuousAt

theorem strictAntiOn (h : StationaryMinimum f x) : StrictAntiOn f (Set.Ioc 0 x) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ ht => (h.continuousAt ht.1).continuousWithinAt
  · rw [interior_Ioc]
    exact fun t ht => h.deriv_neg t ht.1 ht.2

theorem strictMonoOn (h : StationaryMinimum f x) : StrictMonoOn f (Set.Ici x) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (h.continuousAt (h.pos.trans_le ht)).continuousWithinAt
  · rw [interior_Ici]
    exact h.deriv_pos

theorem strictMin (h : StationaryMinimum f x) (ht : 0 < t) (hne : t ≠ x) : f x < f t := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact h.strictAntiOn ⟨ht, hlt.le⟩ ⟨h.pos, le_rfl⟩ hlt
  · exact h.strictMonoOn (Set.mem_Ici.mpr le_rfl) hgt.le hgt

theorem strictMin_nonneg (h : StationaryMinimum f x) (h0 : ContinuousAt f 0)
    (ht : 0 ≤ t) (hne : t ≠ x) : f x < f t := by
  rcases ht.eq_or_lt with rfl | ht'
  · have ha : StrictAntiOn f (Set.Icc 0 x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro t ht
        rcases ht.1.eq_or_lt with he | hp
        · exact he ▸ h0.continuousWithinAt
        · exact (h.continuousAt hp).continuousWithinAt
      · rw [interior_Icc]
        exact fun t ht => h.deriv_neg t ht.1 ht.2
    exact ha ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos
  · exact h.strictMin ht' hne

end StationaryMinimum

/-- At a root of the polynomial factor, the derivative of the minor sum
changes from negative to positive. -/
theorem stationaryMinimum_of_factor_zero {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) {s : ℝ} (hpos : 0 < s)
    (hz : factor q s = 0) : StationaryMinimum (value q) s := by
  have ha := factor_div_strictAntiOn hq hs he
  refine ⟨hpos, ?_, ?_, ?_⟩
  · simpa [hz] using value_hasDerivAt hs s
  · intro t ht hts
    have h : factor q s / s < factor q t / t := ha ht hpos hts
    rw [hz, zero_div, lt_div_iff₀ ht, zero_mul] at h
    rw [(value_hasDerivAt hs t).deriv]
    exact neg_neg_of_pos (mul_pos ht h)
  · intro t hst
    have ht := hpos.trans hst
    have h : factor q t / t < factor q s / s := ha hpos ht hst
    rw [hz, zero_div, div_lt_iff₀ ht, zero_mul] at h
    rw [(value_hasDerivAt hs t).deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg ht h)

/-- A unique stationary point in the normalized variable. The strict minimum
is below both endpoints, and uniqueness even holds on all of `s > 0`. -/
theorem exists_stationaryMinimum {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, StationaryMinimum (value q) s ∧
      value q s < 1 ∧ value q s < minorSum q := by
  obtain ⟨s, h, hz⟩ := exists_factor_zero hq hs he
  have hm := stationaryMinimum_of_factor_zero hq hs he h.1 hz
  refine ⟨s, h, hm, ?_, ?_⟩
  · simpa only [value_zero q] using
      hm.strictMin_nonneg (value_continuous q).continuousAt le_rfl h.1.ne
  · simpa only [value_one q] using hm.strictMin zero_lt_one h.2.ne'

theorem existsUnique_stationary {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) :
    ∃! s, s ∈ Set.Ioo (0 : ℝ) 1 ∧ deriv (value q) s = 0 := by
  obtain ⟨s, h, hm, _⟩ := exists_stationaryMinimum hq hs he
  exact ⟨s, ⟨h, hm.stationary⟩, fun _ ht => hm.unique ht.1.1 ht.2⟩

/-- Comparison directly in the normalized parameter, including support of
size one. No upper bound on the positive stationary parameter is needed. -/
theorem stationary_value {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {s : ℝ} (hpos : 0 < s) (hd : deriv (value q) s = 0) :
    value q s ≤ minorSum q ∧ (value q s < minorSum q ↔ 0 < elem q 2) := by
  rcases (elem_nonneg hq 2).eq_or_lt with hz | he
  · rw [← value_one q, value_constant hq hs hz.symm, ← hz]
    simp
  · obtain ⟨u, _, hm, _, hlt⟩ := exists_stationaryMinimum hq hs he
    rw [hm.unique hpos hd]
    exact ⟨hlt.le, iff_of_true hlt he⟩

/-! ## Passing back to positive lengths -/

open Filter Topology

/-- `a` denotes the sum of the absolute coordinates of the direction. -/
def parameter (a t : ℝ) : ℝ := t * a / (1 + t * a)

theorem parameter_mem {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    parameter a t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold parameter
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem parameter_hasDerivAt {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (parameter a) (a / (1 + t * a) ^ 2) t := by
  have h := (hasDerivAt_id' t).mul_const a
  unfold parameter
  convert h.fun_div (h.const_add 1) (by dsimp; positivity) using 1
  ring

theorem parameter_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (parameter a) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (parameter_hasDerivAt ha ht).continuousAt.continuousWithinAt
  · intro t ht
    have h : 0 ≤ t := interior_subset ht
    rw [(parameter_hasDerivAt ha h).deriv]
    positivity

theorem parameter_surj {a s : ℝ} (ha : 0 < a) (h : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t > 0, parameter a t = s := by
  have h0 := h.1
  have h1 := sub_pos.mpr h.2
  refine ⟨s / ((1 - s) * a), by positivity, ?_⟩
  unfold parameter
  apply (div_eq_iff (by positivity)).mpr
  field_simp
  ring

theorem parameter_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (parameter a) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 + t * a) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const ha)
  have h' : Tendsto (fun t : ℝ => 1 - 1 / (1 + t * a)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h)
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold parameter
  have hd : 0 < 1 + t * a := by positivity
  field_simp
  ring

/-- The normalized minor sum at length `t`. -/
def lengthValue (q : Fin n → ℝ) (a t : ℝ) : ℝ := value q (parameter a t)

theorem lengthValue_tendsto (q : Fin n → ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (lengthValue q a) atTop (𝓝 (minorSum q)) := by
  rw [← value_one q]
  exact ((value_continuous q).tendsto 1).comp (parameter_tendsto ha)

theorem lengthValue_hasDerivAt {q : Fin n → ℝ} (hs : ∑ i, q i = 1) {a t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (lengthValue q a)
      (deriv (value q) (parameter a t) * (a / (1 + t * a) ^ 2)) t := by
  rw [(value_hasDerivAt hs _).deriv]
  exact (value_hasDerivAt hs _).comp t (parameter_hasDerivAt ha ht)

/-- Positive length has exactly one stationary point if the direction
has two positive normalized coordinates. -/
theorem exists_length_minimum {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) {a : ℝ} (ha : 0 < a) :
    ∃ t, StationaryMinimum (lengthValue q a) t ∧
      lengthValue q a t < 1 ∧ lengthValue q a t < minorSum q := by
  obtain ⟨s, h, hm, hleft, hright⟩ := exists_stationaryMinimum hq hs he
  obtain ⟨t, ht, rfl⟩ := parameter_surj ha h
  refine ⟨t, ⟨ht, ?_, ?_, ?_⟩, hleft, hright⟩
  · simpa only [hm.stationary, zero_mul] using lengthValue_hasDerivAt hs ha ht.le
  · intro u hu hut
    rw [(lengthValue_hasDerivAt hs ha hu.le).deriv]
    exact mul_neg_of_neg_of_pos
      (hm.deriv_neg _ (parameter_mem ha hu).1 (parameter_strictMonoOn ha hu.le ht.le hut))
      (by positivity)
  · intro u htu
    have hu := ht.trans htu
    rw [(lengthValue_hasDerivAt hs ha hu.le).deriv]
    exact mul_pos (hm.deriv_pos _ (parameter_strictMonoOn ha ht.le hu.le htu)) (by positivity)

theorem existsUnique_length_stationary {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (he : 0 < elem q 2) {a : ℝ} (ha : 0 < a) :
    ∃! t, 0 < t ∧ deriv (lengthValue q a) t = 0 := by
  obtain ⟨_, hm, _⟩ := exists_length_minimum hq hs he ha
  exact hm.existsUnique


/-! ## Interface to an externally computed determinant and quotient

The minor formula is needed only on positive lengths. The endpoint can either
be computed as `minorSum q` or identified by an independent limit theorem.
-/

theorem StationaryMinimum.congr {f g : ℝ → ℝ} {t : ℝ} (hm : StationaryMinimum f t)
    (hg : ∀ u > 0, g u = f u) : StationaryMinimum g t := by
  have heq (u : ℝ) (hu : 0 < u) : g =ᶠ[𝓝 u] f := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact hg v hv
  refine ⟨hm.pos, hm.hasDerivAt.congr_of_eventuallyEq (heq t hm.pos), ?_, ?_⟩
  · intro u hu hut
    rw [(heq u hu).deriv_eq]
    exact hm.deriv_neg u hu hut
  · intro u htu
    rw [(heq u (hm.pos.trans htu)).deriv_eq]
    exact hm.deriv_pos u htu

theorem endpoint_eq_minorSum {q : Fin n → ℝ}
    {a B : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ t > 0, f t = lengthValue q a t) (hB : Tendsto f atTop (𝓝 B)) :
    B = minorSum q := by
  apply tendsto_nhds_unique hB
  apply (lengthValue_tendsto q ha).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hf t ht).symm

/-- Section 6, including the case of only one positive coordinate. -/
theorem length_dichotomy {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {a B : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ t > 0, f t = lengthValue q a t) (hB : Tendsto f atTop (𝓝 B)) :
    ((∀ i j, 0 < q i → 0 < q j → i = j) ∧ B = 1 ∧ ∀ t > 0, f t = 1) ∨
    ((∃ i j, i ≠ j ∧ 0 < q i ∧ 0 < q j) ∧
      ∃ t, StationaryMinimum f t ∧ f t < 1 ∧ f t < B) := by
  have hend := endpoint_eq_minorSum ha hf hB
  rcases (elem_nonneg hq 2).eq_or_lt with hz | he
  · have hconst := value_constant hq hs hz.symm
    left
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj
      by_contra hij
      exact ((elem_two_pos_iff hq).mpr ⟨i, j, hij, hi, hj⟩).ne hz
    · rw [hend, ← value_one q, hconst]
    · intro t ht
      rw [hf t ht, lengthValue, hconst]
  · obtain ⟨t, hm, h0, h1⟩ := exists_length_minimum hq hs he ha
    right
    refine ⟨(elem_two_pos_iff hq).mp he, t, hm.congr hf, ?_⟩
    rw [hf t hm.pos, hend]
    exact ⟨h0, h1⟩

/-- The nonconstant branch as a uniqueness statement and a strict global
minimum at every stationary positive length. -/
theorem stationary_length {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (hpair : ∃ i j, i ≠ j ∧ 0 < q i ∧ 0 < q j)
    {a B : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ t > 0, f t = lengthValue q a t) (hB : Tendsto f atTop (𝓝 B)) :
    (∃! t, 0 < t ∧ deriv f t = 0) ∧
      ∀ t > 0, deriv f t = 0 →
        f t < B ∧ (∀ u > 0, u ≠ t → f t < f u) ∧
        (∀ u > 0, u < t → deriv f u < 0) ∧ (∀ u, t < u → 0 < deriv f u) := by
  rcases length_dichotomy hq hs ha hf hB with ⟨h, _⟩ | ⟨_, t, hm, _, hlt⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := hpair
    exact (hij (h i j hi hj)).elim
  · refine ⟨hm.existsUnique, ?_⟩
    intro u hu hd
    rw [hm.unique hu hd]
    exact ⟨hlt, fun _ hv hne => hm.strictMin hv hne, hm.deriv_neg, hm.deriv_pos⟩

/-- No stationary reversal. Equality holds exactly for support of size one. -/
theorem no_reversal {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {a B : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ t > 0, f t = lengthValue q a t) (hB : Tendsto f atTop (𝓝 B))
    {t : ℝ} (ht : 0 < t) (hd : deriv f t = 0) :
    f t ≤ B ∧ (f t = B ↔ ∀ i j, 0 < q i → 0 < q j → i = j) := by
  rcases length_dichotomy hq hs ha hf hB with ⟨h, rfl, hc⟩ | ⟨⟨i, j, hij, hi, hj⟩, u, hm, _, hlt⟩
  · rw [hc t ht]
    exact ⟨le_rfl, iff_of_true rfl h⟩
  · rw [hm.unique ht hd]
    exact ⟨hlt.le, iff_of_false hlt.ne fun h => hij (h i j hi hj)⟩

end Stationary.One
