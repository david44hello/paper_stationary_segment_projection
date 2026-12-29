-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Combining the two derivative bounds

The variables `dx` and `dy` in the algebraic estimates are the derivatives
multiplied by the residual life `r`. Ordinary derivatives are denoted by
`x'` and `y'`.

* `cost` and `cost_deriv` give the pointwise estimate, including `x = 1`.
* `integral_cost` uses the scaled inequalities and local control of upward
  increments. `integral_cost_of_survival` specializes it to `x = 1 - (G/S) p`.
* `integral_cost_of_moments` uses the two original moment inequalities.
  `setIntegral_cost` gives the same bound on the initial sublevel set.

To handle possible jumps, we first control the upward increments of
`(G F)²`. This square has nonpositive derivative a.e., hence is nonincreasing.
We then integrate using monotonicity of `G F` itself.
-/

namespace Stationary.Cost

open Set MeasureTheory Filter

noncomputable section

def D (x y : ℝ) := x + y + 3 * x * y
def F (x y : ℝ) := Real.sqrt (2 * x * y / D x y)
def Fx (x y : ℝ) := F x y * y / (2 * x * D x y)
def Fy (x y : ℝ) := F x y * x / (2 * y * D x y)
def A (x y : ℝ) := F x y - (1 - x) * (x * Fx x y + y * Fy x y)
def B (x y : ℝ) := Fx x y / (1 - y) + Fy x y / (1 - x)

variable {x y : ℝ}

theorem D_pos (hx : 0 < x) (hy : 0 < y) : 0 < D x y := by
  unfold D
  positivity

theorem F_pos (hx : 0 < x) (hy : 0 < y) : 0 < F x y := by
  have := D_pos hx hy
  unfold F
  positivity

theorem F_sq (hx : 0 < x) (hy : 0 < y) :
    F x y ^ 2 = 2 * x * y / D x y := by
  have := D_pos hx hy
  exact Real.sq_sqrt (by positivity)

theorem Fx_pos (hx : 0 < x) (hy : 0 < y) : 0 < Fx x y :=
  div_pos (mul_pos (F_pos hx hy) hy) (mul_pos (by positivity) (D_pos hx hy))

theorem Fy_pos (hx : 0 < x) (hy : 0 < y) : 0 < Fy x y :=
  div_pos (mul_pos (F_pos hx hy) hx) (mul_pos (by positivity) (D_pos hx hy))

theorem F_one_one : F 1 1 = Real.sqrt (2 / 5) := by
  norm_num [F, D]

theorem F_le (hx : 0 < x) (hx₁ : x ≤ 1) (hy : 0 < y) (hy₁ : y ≤ 1) :
    F x y ≤ Real.sqrt (2 / 5) := by
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (D_pos hx hy) (by norm_num)]
  unfold D
  nlinarith [mul_le_mul_of_nonneg_left hx₁ hy.le, mul_le_mul_of_nonneg_left hy₁ hx.le]

/-- Chain rule along a curve, including at `X t = 1`. -/
theorem hasDerivAt_F {X Y : ℝ → ℝ} {t x' y' : ℝ}
    (hx : 0 < X t) (hy : 0 < Y t)
    (hX : HasDerivAt X x' t) (hY : HasDerivAt Y y' t) :
    HasDerivAt (fun u => F (X u) (Y u)) (Fx (X t) (Y t) * x' + Fy (X t) (Y t) * y') t := by
  have hd := D_pos hx hy
  have hf := F_pos hx hy
  have hn := (hX.const_mul 2).mul hY
  have hden := (hX.add hY).add ((hX.const_mul 3).mul hY)
  have h := (hn.div hden hd.ne').sqrt (show 2 * X t * Y t / D (X t) (Y t) ≠ 0 by positivity)
  convert h using 1
  · rfl
  change Fx (X t) (Y t) * x' + Fy (X t) (Y t) * y' =
    ((2 * x' * Y t + 2 * X t * y') * D (X t) (Y t) -
      2 * X t * Y t * (x' + y' + (3 * x' * Y t + 3 * X t * y'))) /
      D (X t) (Y t) ^ 2 / (2 * F (X t) (Y t))
  unfold Fx Fy
  field_simp
  rw [F_sq hx hy]
  field_simp
  unfold D
  ring

theorem hasDerivAt_F_left (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u => F u y) (Fx x y) x := by
  simpa using hasDerivAt_F (X := fun u => u) (Y := fun _ => y) (t := x)
    hx hy (hasDerivAt_id' x) (hasDerivAt_const x y)

theorem hasDerivAt_F_right (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (F x) (Fy x y) y := by
  simpa using hasDerivAt_F (X := fun _ => x) (Y := fun u => u) (t := y)
    hx hy (hasDerivAt_const y x) (hasDerivAt_id' y)

/-- The uniform upper bound on the potential cannot be reduced, even
though the upper endpoint for `y` is excluded. -/
theorem F_le_sharp {K : ℝ} (hK : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, F x y ≤ K) :
    Real.sqrt (2 / 5) ≤ K := by
  rw [← F_one_one]
  have h := (hasDerivAt_F_right (x := 1) (y := 1) one_pos one_pos).continuousAt
  apply le_of_tendsto (h.continuousWithinAt (s := Iio (1 : ℝ))).tendsto
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
    with t ht using hK 1 ⟨one_pos, le_rfl⟩ t ht

theorem A_eq (hx : 0 < x) (hy : 0 < y) :
    A x y = F x y * ((1 + x) * (x + y) + 6 * x * y) / (2 * D x y) := by
  have := D_pos hx hy
  unfold A Fx Fy
  field_simp
  unfold D
  ring

theorem A_pos (hx : 0 < x) (hy : 0 < y) : 0 < A x y := by
  rw [A_eq hx hy]
  have := D_pos hx hy
  have := F_pos hx hy
  positivity

theorem B_pos (hx : 0 < x) (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1) :
    0 < B x y :=
  add_pos (div_pos (Fx_pos hx hy) (sub_pos.mpr hy₁))
    (div_pos (Fy_pos hx hy) (sub_pos.mpr hx₁))

/-- Product formula for the constant and quadratic terms of the cost. -/
theorem four_mul_A_mul_B_eq (hx : 0 < x) (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1) :
    4 * A x y * B x y =
      2 * ((1 + x) * (x + y) + 6 * x * y) / D x y ^ 3 *
        (x ^ 2 / (1 - x) + y ^ 2 / (1 - y)) := by
  have hd := D_pos hx hy
  have h₁ := sub_pos.mpr hx₁
  have h₂ := sub_pos.mpr hy₁
  have hb : B x y = F x y * (x ^ 2 / (1 - x) + y ^ 2 / (1 - y)) /
      (2 * x * y * D x y) := by
    unfold B Fx Fy
    field_simp
    ring
  rw [A_eq hx hy, hb]
  calc
    _ = F x y ^ 2 * (((1 + x) * (x + y) + 6 * x * y) *
        (x ^ 2 / (1 - x) + y ^ 2 / (1 - y))) / (x * y * D x y ^ 2) := by
      ring
    _ = _ := by
      rw [F_sq hx hy]
      field_simp

/-- The error in replacing the two denominators by their average is nonnegative. -/
theorem reciprocal_pair (hx : 0 < x) (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1) :
    2 * (x ^ 2 + y ^ 2) ≤ (2 - (x + y)) * (x ^ 2 / (1 - x) + y ^ 2 / (1 - y)) := by
  have h₁ := sub_pos.mpr hx₁
  have h₂ := sub_pos.mpr hy₁
  rw [← sub_nonneg]
  calc
    _ ≤ (x - y) ^ 2 * (x * (1 - y) + y) / ((1 - x) * (1 - y)) := by positivity
    _ = _ := by field_simp; ring

/-- Polynomial step with the signed difference `z = (y - x) / (x + y)`. -/
theorem polynomial_bound {u z : ℝ} (hu : 0 < u) (hz : z ≤ 1) :
    (1 - u) * (1 + 3 * u / 2) ^ 3 < (1 + 4 * u - u * z) * (1 + z ^ 2) := by
  calc
    _ < 1 + 4 * u - u ^ 2 / 4 := by
      rw [← sub_pos]
      calc
        0 < u * (((27 * u - 10) ^ 2 + 8) / 216 + 27 * u ^ 3 / 8) := by positivity
        _ = _ := by ring
    _ ≤ _ := by
      have hz' : 0 ≤ 4 - z := by linarith
      nlinarith only [sq_nonneg (z - u / 2), mul_nonneg (mul_nonneg hu.le hz') (sq_nonneg z)]

/-- The sharp product criterion, strict throughout the open square. -/
theorem one_lt_four_mul_A_mul_B (hx : 0 < x) (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1) :
    1 < 4 * A x y * B x y := by
  let s := x + y
  let u := 2 * x * y / s
  let z := (y - x) / s
  let P := x ^ 2 / (1 - x) + y ^ 2 / (1 - y)
  have hs : 0 < s := add_pos hx hy
  have hu : 0 < u := by unfold u; positivity
  have hsu : s * u = 2 * x * y := by unfold u; field_simp
  have hsz : s * z = y - x := by unfold z; field_simp
  have hz : z ≤ 1 := by
    rw [show z = (y - x) / s from rfl, div_le_iff₀ hs]
    unfold s
    linarith
  have hu₂ : 2 * u ≤ s := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_left_comm, hsu]
    unfold s
    nlinarith [sq_nonneg (x - y)]
  have hu₁ : 0 < 1 - u := by unfold s at hu₂; linarith
  have hxu : u * (1 - z) ≤ x := by
    have he : s * (1 - z) = 2 * x := by rw [mul_sub, hsz]; unfold s; ring
    linarith only [mul_le_mul_of_nonneg_right hu₂ (sub_nonneg.mpr hz), he]
  have hp : 0 ≤ P := by
    have := sub_pos.mpr hx₁
    have := sub_pos.mpr hy₁
    unfold P
    positivity
  have hpair : s ^ 2 * (1 + z ^ 2) ≤ 2 * (1 - u) * P := by
    calc
      _ = s ^ 2 + (s * z) ^ 2 := by ring
      _ = 2 * (x ^ 2 + y ^ 2) := by rw [hsz]; unfold s; ring
      _ ≤ (2 - s) * P := reciprocal_pair hx hx₁ hy hy₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp
  have hstep : (1 + 4 * u - u * z) ≤ 1 + x + 3 * u := by linarith
  have hmain : (1 - u) * (1 + 3 * u / 2) ^ 3 <
      (1 + x + 3 * u) * (1 + z ^ 2) :=
    (polynomial_bound hu hz).trans_le (mul_le_mul_of_nonneg_right hstep (by positivity))
  have hD : D x y = s * (1 + 3 * u / 2) := by
    unfold D
    change s + 3 * x * y = _
    linarith only [hsu]
  have hH : (1 + x) * (x + y) + 6 * x * y = s * (1 + x + 3 * u) := by
    change (1 + x) * s + 6 * x * y = _
    linarith only [hsu]
  rw [four_mul_A_mul_B_eq hx hx₁ hy hy₁, div_mul_eq_mul_div, lt_div_iff₀ (by
    exact pow_pos (D_pos hx hy) _), one_mul, hD, hH]
  apply lt_of_mul_lt_mul_left _ hu₁.le
  calc
    _ = s ^ 3 * ((1 - u) * (1 + 3 * u / 2) ^ 3) := by ring
    _ < s ^ 3 * ((1 + x + 3 * u) * (1 + z ^ 2)) :=
      mul_lt_mul_of_pos_left hmain (by positivity)
    _ = (s * (1 + x + 3 * u)) * (s ^ 2 * (1 + z ^ 2)) := by ring
    _ ≤ (s * (1 + x + 3 * u)) * (2 * (1 - u) * P) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = _ := by unfold P; ring

/-- Completing the square in the scalar speed. -/
theorem quadratic_bound {a b : ℝ} (hb : 0 < b) (hab : 1 < 4 * a * b) (v : ℝ) :
    v < a + b * v ^ 2 := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * b by positivity)
  nlinarith only [hab, sq_nonneg (2 * b * v - 1)]

/-- Interior estimate before minimizing over speeds. -/
theorem quadratic_le {dx dy v : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1)
    (h₁ : v ^ 2 ≤ (1 - y) * (x * (1 - x) - dx))
    (h₂ : v ^ 2 ≤ (1 - x) * ((1 - x) * y - dy)) :
    A x y + B x y * v ^ 2 ≤ F x y - (Fx x y * dx + Fy x y * dy) := by
  have hdx := (div_le_iff₀' (sub_pos.mpr hy₁)).mpr h₁
  have hdy := (div_le_iff₀' (sub_pos.mpr hx₁)).mpr h₂
  have hdx' := mul_le_mul_of_nonneg_left hdx (Fx_pos hx hy).le
  have hdy' := mul_le_mul_of_nonneg_left hdy (Fy_pos hx hy).le
  unfold A B
  simp only [div_eq_mul_inv] at hdx' hdy' ⊢
  linarith only [hdx', hdy']

/-- At `x = 1` the second squared bound forces zero speed. The first
bound forces `dx ≤ 0`. Only the sign of `dy` needs to be supplied. -/
theorem cost_at_one {dx dy v : ℝ} (hy : 0 < y) (hy₁ : y < 1)
    (h₁ : v ^ 2 ≤ (1 - y) * (1 * (1 - 1) - dx))
    (h₂ : v ^ 2 ≤ (1 - 1) * ((1 - 1) * y - dy)) (hdy : dy ≤ 0) :
    v < F 1 y - (Fx 1 y * dx + Fy 1 y * dy) := by
  have hv : v = 0 := by nlinarith
  have hdx : dx ≤ 0 := by
    have h := nonneg_of_mul_nonneg_right ((sq_nonneg v).trans h₁) (sub_pos.mpr hy₁)
    linarith
  have hx : (0 : ℝ) < 1 := one_pos
  linarith only [hv, F_pos hx hy, mul_nonpos_of_nonneg_of_nonpos (Fx_pos hx hy).le hdx,
    mul_nonpos_of_nonneg_of_nonpos (Fy_pos hx hy).le hdy]

/-- The two squared cost inequalities and the endpoint sign suffice.
No differentiability or sign of the speed is needed in this algebraic statement. -/
theorem cost {dx dy v : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (hy : 0 < y) (hy₁ : y < 1)
    (h₁ : v ^ 2 ≤ (1 - y) * (x * (1 - x) - dx))
    (h₂ : v ^ 2 ≤ (1 - x) * ((1 - x) * y - dy))
    (hend : x = 1 → dy ≤ 0) :
    v < F x y - (Fx x y * dx + Fy x y * dy) := by
  rcases hx₁.eq_or_lt with rfl | hx'
  · exact cost_at_one hy hy₁ h₁ h₂ (hend rfl)
  exact (quadratic_bound (B_pos hx hx' hy hy₁) (one_lt_four_mul_A_mul_B hx hx' hy hy₁) v).trans_le
    (quadratic_le hx hx' hy hy₁ h₁ h₂)

/-- The cost estimate in terms of ordinary derivatives and the multiplier `r`. -/
theorem cost_deriv {X Y : ℝ → ℝ} {t x' y' r v : ℝ}
    (hx : 0 < X t) (hx₁ : X t ≤ 1) (hy : 0 < Y t) (hy₁ : Y t < 1)
    (hX : HasDerivAt X x' t) (hY : HasDerivAt Y y' t)
    (h₁ : v ^ 2 ≤ (1 - Y t) * (X t * (1 - X t) - r * x'))
    (h₂ : v ^ 2 ≤ (1 - X t) * ((1 - X t) * Y t - r * y'))
    (hend : X t = 1 → r * y' ≤ 0) :
    v ≤ F (X t) (Y t) - r * deriv (fun u => F (X u) (Y u)) t := by
  rw [(hasDerivAt_F hx hy hX hY).deriv]
  convert (cost hx hx₁ hy hy₁ h₁ h₂ hend).le using 1
  ring

/-- With `G' = -S` the derivative of the potential pays for the weighted speed. -/
theorem weighted_cost {X Y G : ℝ → ℝ} {t x' y' S v : ℝ}
    (hx : 0 < X t) (hx₁ : X t ≤ 1) (hy : 0 < Y t) (hy₁ : Y t < 1)
    (hS : 0 < S) (hG : HasDerivAt G (-S) t)
    (hX : HasDerivAt X x' t) (hY : HasDerivAt Y y' t)
    (h₁ : v ^ 2 ≤ (1 - Y t) * (X t * (1 - X t) - G t / S * x'))
    (h₂ : v ^ 2 ≤ (1 - X t) * ((1 - X t) * Y t - G t / S * y'))
    (hend : X t = 1 → G t / S * y' ≤ 0) :
    ∃ d, HasDerivAt (fun u => G u * F (X u) (Y u)) d t ∧ S * v ≤ -d := by
  refine ⟨_, hG.mul (hasDerivAt_F hx hy hX hY), ?_⟩
  have h := cost_deriv hx hx₁ hy hy₁ hX hY h₁ h₂ hend
  rw [(hasDerivAt_F hx hy hX hY).deriv] at h
  apply (mul_le_mul_of_nonneg_left h hS.le).trans
  apply le_of_eq
  field_simp
  ring


section Variation

variable {a b : ℝ} {f g : ℝ → ℝ}

/-- The upward increments of `f` on a compact interval are bounded by
those of an absolutely continuous nondecreasing function. Downward jumps
are allowed. -/
def Controlled (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ c, AbsolutelyContinuousOnInterval c a b ∧ MonotoneOn c (Icc a b) ∧
    MonotoneOn (fun t => c t - f t) (Icc a b)

/-- The integral of the absolute derivative controls the increments. -/
theorem exists_ac_control (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    ∃ c, AbsolutelyContinuousOnInterval c a b ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |f t - f s| ≤ c t - c s := by
  have hi := hf.intervalIntegrable_deriv.abs
  refine ⟨_, hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc, ?_⟩
  intro s hs t ht hst
  rw [← uIcc_of_le hab] at hs ht
  rw [intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc_left ht)) (hi.mono_set (uIcc_subset_uIcc_left hs)),
    ← (hf.mono (uIcc_subset_uIcc hs ht)).integral_deriv_eq_sub]
  exact intervalIntegral.abs_integral_le_integral_abs hst

theorem controlled_of_ac (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    Controlled f a b := by
  obtain ⟨c, hc, h⟩ := exists_ac_control hab hf
  refine ⟨c, hc, ?_, ?_⟩
  · intro s hs t ht hst
    exact sub_nonneg.mp ((abs_nonneg _).trans (h s hs t ht hst))
  · intro s hs t ht hst
    linarith only [(le_abs_self _).trans (h s hs t ht hst)]

/-- In particular the AC plus nonincreasing decomposition suffices. -/
theorem Controlled.add_antitone (hf : Controlled f a b) (hg : AntitoneOn g (Icc a b)) :
    Controlled (fun t => f t + g t) a b := by
  obtain ⟨c, hc, hm, h⟩ := hf
  refine ⟨c, hc, hm, ?_⟩
  intro s hs t ht hst
  linarith only [h hs ht hst, hg hs ht hst]

/-- Directly handles `x = 1 - r p`. No assumption on the singular
part of any derivative is necessary. -/
theorem controlled_one_sub_mul {r p : ℝ → ℝ} (hab : a ≤ b)
    (hr : AbsolutelyContinuousOnInterval r a b) (hr₀ : ∀ t ∈ Icc a b, 0 ≤ r t)
    (hp : MonotoneOn p (Icc a b)) :
    Controlled (fun t => 1 - r t * p t) a b := by
  obtain ⟨c, hc, h⟩ := exists_ac_control hab hr
  let k := |p a| + |p b|
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨_, hc.const_mul k, ?_, ?_⟩
  · intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp ((abs_nonneg _).trans (h s hs t ht hst))) hk
  · intro s hs t ht hst
    have hps : |p s| ≤ k := by
      have ha := hp (left_mem_Icc.mpr hab) hs hs.1
      have hb := hp hs (right_mem_Icc.mpr hab) hs.2
      unfold k
      rw [abs_le]
      constructor <;> linarith [le_abs_self (p b), neg_le_abs (p a), abs_nonneg (p b), abs_nonneg (p a)]
    have h₁ : (r s - r t) * p s ≤ (c t - c s) * k := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (h s hs t ht hst) hps (abs_nonneg _) ((abs_nonneg _).trans (h s hs t ht hst))
    have h₂ := mul_le_mul_of_nonneg_left (hp hs ht hst) (hr₀ t ht)
    linarith only [h₁, h₂]

theorem Controlled.ae_differentiableAt (hf : Controlled f a b) :
    ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ f t := by
  obtain ⟨c, _, hc, hm⟩ := hf
  filter_upwards [hc.ae_differentiableWithinAt_of_mem, hm.ae_differentiableWithinAt_of_mem]
    with t h₁ h₂ ht
  have ht' := Ioo_subset_Icc_self ht
  have h := (h₁ ht').sub (h₂ ht')
  have he : (c - fun t => c t - f t) = f := by ext; simp
  rw [he] at h
  exact h.differentiableAt (Icc_mem_nhds ht.1 ht.2)

/-- The fundamental inequality for a function with no singular increase.
We apply the monotone derivative integral bound to `c - f` and the
absolutely continuous fundamental theorem to `c`. -/
theorem Controlled.antitoneOn (hf : Controlled f a b)
    (hd : ∀ᵐ t, t ∈ Ioo a b → ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    AntitoneOn f (Icc a b) := by
  obtain ⟨c, hc, _, hm⟩ := hf
  intro s hs t ht hst
  have hsub := uIcc_subset_Icc hs ht
  have hc' := hc.mono (show uIcc s t ⊆ uIcc a b by
    rw [uIcc_of_le (hs.1.trans hs.2)]
    exact hsub)
  have hm' := hm.mono hsub
  have hi := hm'.intervalIntegral_deriv_mem_uIcc
  have hst' := hm hs ht hst
  rw [uIcc_of_le (sub_nonneg.mpr hst')] at hi
  have hle : (∫ u in s..t, deriv c u) ≤ ∫ u in s..t, deriv (fun r => c r - f r) u := by
    apply intervalIntegral.integral_mono_ae_restrict hst
      hc'.intervalIntegrable_deriv hm'.intervalIntegrable_deriv
    rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyLE,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hc'.ae_differentiableAt, hd] with u hu hd' hu'
    have hus : u ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioo_subset_Icc_self hu'
    obtain ⟨d, hfd, hd₀⟩ := hd' ⟨hs.1.trans_lt hu'.1, hu'.2.trans_le ht.2⟩
    rw [((hu hus).hasDerivAt.fun_sub hfd).deriv]
    linarith only [hd₀]
  rw [hc'.integral_deriv_eq_sub] at hle
  linarith only [hle.trans hi.2]

end Variation


/-- Increment inequality for the square. Its coefficients are bounded all
the way to the axes, even if `F` has unbounded partial derivatives there. -/
theorem F_sq_sub_le {x' y' u w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hxx : x' - x ≤ u) (hyy : y' - y ≤ w) :
    F x' y' ^ 2 - F x y ^ 2 ≤ 2 * (u + w) := by
  have h := D_pos hx hy
  have h' := D_pos hx' hy'
  have hxD : x * x' ≤ D x y * D x' y' := by
    apply mul_le_mul _ _ hx'.le h.le <;> unfold D <;> nlinarith
  have hyD : y * y' ≤ D x y * D x' y' := by
    apply mul_le_mul _ _ hy'.le h.le <;> unfold D <;> nlinarith
  calc
    _ = 2 * ((x' - x) * (y * y') + (y' - y) * (x * x')) / (D x y * D x' y') := by
      rw [F_sq hx hy, F_sq hx' hy']
      field_simp
      unfold D
      ring
    _ ≤ 2 * (u * (D x y * D x' y') + w * (D x y * D x' y')) / (D x y * D x' y') := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hxx hyD (by positivity) hu)
        (mul_le_mul hyy hxD (by positivity) hw)) (by norm_num)
    _ = _ := by field_simp

/-- `(G F)²` has no singular increase. This does not require uniform
positive lower bounds for `X` or `Y`. -/
theorem controlled_potential_sq {X Y G : ℝ → ℝ} {a b : ℝ}
    (hX : Controlled X a b) (hY : Controlled Y a b)
    (hx : ∀ t ∈ Icc a b, 0 < X t) (hy : ∀ t ∈ Icc a b, 0 < Y t)
    (hG : AntitoneOn G (Icc a b)) (hG₀ : ∀ t ∈ Icc a b, 0 ≤ G t) :
    Controlled (fun t => (G t * F (X t) (Y t)) ^ 2) a b := by
  obtain ⟨p, hp, hpm, hpx⟩ := hX
  obtain ⟨q, hq, hqm, hqy⟩ := hY
  refine ⟨_, (hp.add hq).const_mul (2 * G a ^ 2), ?_, ?_⟩
  · intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left (add_le_add (hpm hs ht hst) (hqm hs ht hst)) (by positivity)
  · intro s hs t ht hst
    have hp' := sub_nonneg.mpr (hpm hs ht hst)
    have hq' := sub_nonneg.mpr (hqm hs ht hst)
    have hf := F_sq_sub_le (hx s hs) (hy s hs) (hx t ht) (hy t ht) hp' hq'
      (by linarith only [hpx hs ht hst]) (by linarith only [hqy hs ht hst])
    have hgs := hG₀ s hs
    have hgt := hG₀ t ht
    have hgs' := hG (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hgt (hG hs ht hst) 2) (sq_nonneg (F (X t) (Y t)))
    have h₂ := mul_le_mul_of_nonneg_left hf (sq_nonneg (G s))
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hgs hgs' 2) (show 0 ≤ 2 * (p t - p s + (q t - q s)) by positivity)
    simp only [Pi.add_apply, mul_pow]
    linarith only [h₁, h₂, h₃]


section Integrate

variable {a b M : ℝ} {H W : ℝ → ℝ}

/-- A nonnegative potential is nonincreasing if its square has no
singular increase and its ordinary derivative is nonpositive a.e. -/
theorem antitoneOn_of_controlled_sq
    (hc : Controlled (fun t => H t ^ 2) a b)
    (hH₀ : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hd : ∀ᵐ t, t ∈ Ioo a b → ∃ d, HasDerivAt H d t ∧ d ≤ 0) :
    AntitoneOn H (Icc a b) := by
  have hs : AntitoneOn (fun t => H t ^ 2) (Icc a b) := by
    apply hc.antitoneOn
    filter_upwards [hd] with t ht ht'
    obtain ⟨d, hd', hd₀⟩ := ht ht'
    have h₀ := hH₀ t (Ioo_subset_Icc_self ht')
    simp only [sq]
    exact ⟨_, hd'.mul hd', add_nonpos (mul_nonpos_of_nonpos_of_nonneg hd₀ h₀)
      (mul_nonpos_of_nonneg_of_nonpos h₀ hd₀)⟩
  intro s hs' t ht hst
  exact le_of_sq_le_sq (hs hs' ht hst) (hH₀ s hs')

/-- Integrate against the ordinary derivative of a nonincreasing potential.
A singular downward change can only improve the upper bound. -/
theorem integral_le_drop (hab : a ≤ b)
    (hH : AntitoneOn H (Icc a b))
    (hW : AEStronglyMeasurable W (volume.restrict (Ioo a b)))
    (hd : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ W t ∧ ∃ d, HasDerivAt H d t ∧ W t ≤ -d) :
    IntervalIntegrable W volume a b ∧ (∫ t in a..b, W t) ≤ H a - H b := by
  have hm : MonotoneOn (-H) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun s hs t ht hst => neg_le_neg (hH hs ht hst)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ W t ∧ W t ≤ deriv (-H) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hd] with t ht ht'
    obtain ⟨hwt, d, hd', hwd⟩ := ht ht'
    exact ⟨hwt, by rw [hd'.neg.deriv]; exact hwd⟩
  have hi := hm.intervalIntegrable_deriv
  have hi' : IntervalIntegrable W volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi ⊢
    exact Integrable.mono_nonneg hi hW (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  refine ⟨hi', ?_⟩
  have hle : W ≤ᵐ[volume.restrict (Icc a b)] deriv (-H) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hbound.mono fun _ h => h.2
  apply (intervalIntegral.integral_mono_ae_restrict hab hi' hi hle).trans
  have h := hm.intervalIntegral_deriv_mem_uIcc
  have h' := hm left_mem_uIcc right_mem_uIcc hab
  rw [uIcc_of_le (sub_nonneg.mpr h')] at h
  simpa only [Pi.neg_apply, neg_sub_neg] using h.2

/-- Endpoint-free version. Extend the potential by its a priori upper
and lower bounds. Neither continuity nor differentiability at the two
endpoints is needed. -/
theorem integral_le_of_antitoneOn_Ioo (hab : a ≤ b) (hM : 0 ≤ M)
    (hH : AntitoneOn H (Ioo a b))
    (hH₀ : ∀ t ∈ Ioo a b, 0 ≤ H t) (hHM : ∀ t ∈ Ioo a b, H t ≤ M)
    (hW : AEStronglyMeasurable W (volume.restrict (Ioo a b)))
    (hd : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ W t ∧ ∃ d, HasDerivAt H d t ∧ W t ≤ -d) :
    IntervalIntegrable W volume a b ∧ (∫ t in a..b, W t) ≤ M := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [hM]
  let U := fun t => if t ≤ a then M else if b ≤ t then 0 else H t
  have hu : ∀ t, 0 ≤ U t ∧ U t ≤ M := by
    intro t
    unfold U
    split_ifs with ha hb
    · exact ⟨hM, le_rfl⟩
    · exact ⟨le_rfl, hM⟩
    · exact ⟨hH₀ t ⟨not_le.mp ha, not_le.mp hb⟩, hHM t ⟨not_le.mp ha, not_le.mp hb⟩⟩
  have hue : ∀ t ∈ Ioo a b, U t = H t := fun t ht => by
    simp [U, not_le.mpr ht.1, not_le.mpr ht.2]
  have hm : AntitoneOn U (Icc a b) := by
    intro s _ t _ hst
    by_cases hs : s ≤ a
    · rw [show U s = M by simp [U, hs]]
      exact (hu t).2
    by_cases ht : b ≤ t
    · rw [show U t = 0 by simp [U, ht, (hab.trans_le ht).not_ge]]
      exact (hu s).1
    have hs' : s ∈ Ioo a b := ⟨not_le.mp hs, hst.trans_lt (not_le.mp ht)⟩
    have ht' : t ∈ Ioo a b := ⟨(not_le.mp hs).trans_le hst, not_le.mp ht⟩
    rw [hue s hs', hue t ht']
    exact hH hs' ht' hst
  have hd' : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ W t ∧ ∃ d, HasDerivAt U d t ∧ W t ≤ -d := by
    filter_upwards [hd] with t ht ht'
    obtain ⟨hwt, d, htd, hwd⟩ := ht ht'
    refine ⟨hwt, d, htd.congr_of_eventuallyEq ?_, hwd⟩
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs using hue s hs
  simpa [U, hab.not_ge] using integral_le_drop hab.le hm hW hd'

end Integrate


section CostIntegral

variable {X Y G S v : ℝ → ℝ} {a b : ℝ} {U : Set ℝ}

/-- The hypotheses from the two derivative bounds at a regular point.
Here `dx` and `dy` are the scaled derivatives. -/
structure Bounds (x y dx dy v : ℝ) : Prop where
  first : v ^ 2 ≤ (1 - y) * (x * (1 - x) - dx)
  second : v ^ 2 ≤ (1 - x) * ((1 - x) * y - dy)
  endpoint : x = 1 → dy ≤ 0

/-- The coefficient of the speed is optimal for the two pointwise
inequalities. Take equal coordinates and both derivatives zero, so that
both squared bounds are attained. -/
theorem cost_sharp {K : ℝ} (hK : 1 < K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v > 0, Bounds t t 0 0 v ∧
      F t t - (Fx t t * 0 + Fy t t * 0) < K * v := by
  have hK₀ : 0 < K := zero_lt_one.trans hK
  let t := (K - 1) / (2 * K)
  have ht : 0 < t := div_pos (sub_pos.mpr hK) (by positivity)
  have ht' : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hv : 0 < (1 - t) * Real.sqrt t := mul_pos (sub_pos.mpr ht') (Real.sqrt_pos.mpr ht)
  refine ⟨t, ⟨ht, ht'⟩, _, hv, ?_, ?_⟩
  · constructor
    · rw [mul_pow, Real.sq_sqrt ht.le]
      exact le_of_eq (by ring)
    · rw [mul_pow, Real.sq_sqrt ht.le]
      exact le_of_eq (by ring)
    · exact fun _ => le_rfl
  · have hF : F t t ≤ Real.sqrt t := by
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ (D_pos ht ht)]
      unfold D
      linarith only [show 0 ≤ t ^ 3 by positivity]
    have hKt : K * t = (K - 1) / 2 := by unfold t; field_simp
    have h₁ : 1 < K * (1 - t) := by linarith only [hKt, hK]
    simp only [mul_zero, add_zero, sub_zero, ← mul_assoc]
    exact hF.trans_lt (lt_mul_of_one_lt_left (Real.sqrt_pos.mpr ht) h₁)

/-- The ordinary derivatives of both coordinates exist almost everywhere
as a consequence of the local variation control. -/
theorem ae_weighted_cost
    (hX : ∀ c ∈ U, ∀ d ∈ U, c < d → Controlled X c d)
    (hY : ∀ c ∈ U, ∀ d ∈ U, c < d → Controlled Y c d)
    (hx : ∀ t ∈ U, X t ∈ Ioc 0 1) (hy : ∀ t ∈ U, Y t ∈ Ioo 0 1)
    (hS : ∀ t ∈ U, 0 < S t)
    (hd : ∀ᵐ t, t ∈ U → HasDerivAt G (-S t) t)
    (hv : ∀ᵐ t, t ∈ U → 0 ≤ v t)
    (hb : ∀ᵐ t, t ∈ U → Bounds (X t) (Y t) (G t / S t * deriv X t)
      (G t / S t * deriv Y t) (v t)) :
    ∀ᵐ t, t ∈ U → 0 ≤ S t * v t ∧
      ∃ d, HasDerivAt (fun u => G u * F (X u) (Y u)) d t ∧ S t * v t ≤ -d := by
  apply ae_of_mem_of_ae_of_mem_inter_Ioo
  intro c d hc hd' hcd
  filter_upwards [(hX c hc d hd' hcd).ae_differentiableAt,
    (hY c hc d hd' hcd).ae_differentiableAt, hd, hv, hb] with t hxt hyt hgt hvt hbt ht
  have h := hbt ht.1
  exact ⟨mul_nonneg (hS t ht.1).le (hvt ht.1),
    weighted_cost (hx t ht.1).1 (hx t ht.1).2 (hy t ht.1).1 (hy t ht.1).2
      (hS t ht.1) (hgt ht.1) (hxt ht.2).hasDerivAt (hyt ht.2).hasDerivAt
      h.first h.second h.endpoint⟩

/-- Sharp integrated bound on an interval with only local control on the
open interior. The hypotheses allow both coordinates to have downward jumps.
The potential itself need not have specified values at either endpoint. -/
theorem integral_cost (hab : a ≤ b)
    (hX : ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, c < d → Controlled X c d)
    (hY : ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, c < d → Controlled Y c d)
    (hx : ∀ t ∈ Ioo a b, X t ∈ Ioc 0 1) (hy : ∀ t ∈ Ioo a b, Y t ∈ Ioo 0 1)
    (hS : ∀ t ∈ Ioo a b, 0 < S t)
    (hG : ∀ t ∈ Ioo a b, G t ∈ Icc 0 1) (hm : AntitoneOn G (Ioo a b))
    (hd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt G (-S t) t)
    (hv : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ v t)
    (hmeas : AEStronglyMeasurable (fun t => S t * v t) (volume.restrict (Ioo a b)))
    (hb : ∀ᵐ t, t ∈ Ioo a b → Bounds (X t) (Y t) (G t / S t * deriv X t)
      (G t / S t * deriv Y t) (v t)) :
    IntervalIntegrable (fun t => S t * v t) volume a b ∧
      (∫ t in a..b, S t * v t) ≤ Real.sqrt (2 / 5) := by
  let H := fun t => G t * F (X t) (Y t)
  have hH₀ : ∀ t ∈ Ioo a b, 0 ≤ H t :=
    fun t ht => mul_nonneg (hG t ht).1 (F_pos (hx t ht).1 (hy t ht).1).le
  have hH₁ : ∀ t ∈ Ioo a b, H t ≤ Real.sqrt (2 / 5) := by
    intro t ht
    exact (mul_le_of_le_one_left (F_pos (hx t ht).1 (hy t ht).1).le (hG t ht).2).trans
      (F_le (hx t ht).1 (hx t ht).2 (hy t ht).1 (hy t ht).2.le)
  have hdH := ae_weighted_cost hX hY hx hy hS hd hv hb
  refine integral_le_of_antitoneOn_Ioo hab (Real.sqrt_nonneg _) ?_ hH₀ hH₁ hmeas hdH
  intro c hc d hd' hcd
  rcases hcd.eq_or_lt with rfl | hcd
  · exact le_rfl
  have hsub : Icc c d ⊆ Ioo a b :=
    fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd'.2⟩
  have hs : Controlled (fun t => H t ^ 2) c d :=
    controlled_potential_sq (hX c hc d hd' hcd) (hY c hc d hd' hcd)
      (fun t ht => (hx t (hsub ht)).1) (fun t ht => (hy t (hsub ht)).1)
      (hm.mono hsub) (fun t ht => (hG t (hsub ht)).1)
  have hanti : AntitoneOn H (Icc c d) := by
    apply antitoneOn_of_controlled_sq hs (fun t ht => hH₀ t (hsub ht))
    filter_upwards [hdH] with t ht ht'
    obtain ⟨hw, z, hz, hwz⟩ := ht (hsub (Ioo_subset_Icc_self ht'))
    exact ⟨z, hz, by linarith only [hw, hwz]⟩
  exact hanti (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd.le

theorem Controlled.congr (hX : Controlled X a b) (h : EqOn X Y (Icc a b)) :
    Controlled Y a b := by
  obtain ⟨c, hc, hm, hm'⟩ := hX
  refine ⟨c, hc, hm, ?_⟩
  intro s hs t ht hst
  dsimp only
  rw [← h hs, ← h ht]
  exact hm' hs ht hst

/-- For `x = 1 - (G / S) p` we may group the factors as `1 - G (p / S)`.
Thus monotonicity of `p / S` and absolute continuity of `G` already suffice. -/
theorem controlled_of_survival {p : ℝ → ℝ}
    (hab : a ≤ b) (hG : AbsolutelyContinuousOnInterval G a b)
    (hG₀ : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hS : ∀ t ∈ Icc a b, 0 < S t) (hSm : AntitoneOn S (Icc a b))
    (hp₀ : ∀ t ∈ Icc a b, 0 ≤ p t) (hp : MonotoneOn p (Icc a b))
    (hX : ∀ t ∈ Icc a b, X t = 1 - G t / S t * p t) : Controlled X a b := by
  have hq : MonotoneOn (fun t => p t / S t) (Icc a b) := by
    intro s hs t ht hst
    exact div_le_div₀ (hp₀ t ht) (hp hs ht hst) (hS t ht) (hSm hs ht hst)
  apply (controlled_one_sub_mul hab hG hG₀ hq).congr
  intro t ht
  rw [hX t ht]
  ring

end CostIntegral


section Survival

variable {M T : ℝ} {S G X Y p v : ℝ → ℝ}

/-- Properties of the tail integral needed for the cost bound. -/
theorem tail_integral (hM : 0 ≤ M)
    (hS : ∀ t ∈ Ioo 0 M, 0 < S t) (hnorm : (∫ t in (0 : ℝ)..M, S t) = 1)
    (hG : ∀ t, G t = ∫ u in t..M, S u) :
    AbsolutelyContinuousOnInterval G 0 M ∧ AntitoneOn G (Icc 0 M) ∧
      (∀ t ∈ Icc 0 M, G t ∈ Icc 0 1) ∧
      (∀ᵐ t, t ∈ Ioo 0 M → HasDerivAt G (-S t) t) := by
  have hi : IntervalIntegrable S volume 0 M := by
    by_contra h
    exact zero_ne_one ((intervalIntegral.integral_undef h).symm.trans hnorm)
  have he : G = -(fun t => ∫ u in M..t, S u) := by
    ext t
    rw [hG, Pi.neg_apply, intervalIntegral.integral_symm]
  have hc : AbsolutelyContinuousOnInterval G 0 M := by
    rw [he]
    exact (hi.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).neg
  have hd : ∀ᵐ t, t ∈ Ioo 0 M → HasDerivAt G (-S t) t := by
    rw [he]
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
    exact (ht (by rw [uIcc_of_le hM]; exact Ioo_subset_Icc_self ht') M right_mem_uIcc).neg
  have hm : AntitoneOn G (Icc 0 M) := by
    apply (controlled_of_ac hM hc).antitoneOn
    filter_upwards [hd] with t ht ht'
    exact ⟨_, ht ht', neg_nonpos.mpr (hS t ht').le⟩
  refine ⟨hc, hm, ?_, hd⟩
  intro t ht
  have hlo := hm ht (right_mem_Icc.mpr hM) ht.2
  have hhi := hm (left_mem_Icc.mpr hM) ht ht.1
  rw [hG M, intervalIntegral.integral_same] at hlo
  rw [hG 0, hnorm] at hhi
  exact ⟨hlo, hhi⟩

/-- The survival-function version. The multiplier is `G / S`, where `G`
is the normalized tail integral. The sign condition on `Y'` is only
required at `X = 1`. -/
theorem integral_cost_of_survival (hT : 0 ≤ T) (hTM : T ≤ M)
    (hS : ∀ t ∈ Ioo 0 M, 0 < S t) (hSm : AntitoneOn S (Ioo 0 T))
    (hnorm : (∫ t in (0 : ℝ)..M, S t) = 1)
    (hG : ∀ t, G t = ∫ u in t..M, S u)
    (hp₀ : ∀ t ∈ Ioo 0 T, 0 ≤ p t) (hp : MonotoneOn p (Ioo 0 T))
    (hX : ∀ t ∈ Ioo 0 T, X t = 1 - G t / S t * p t)
    (hx : ∀ t ∈ Ioo 0 T, 0 < X t) (hy : ∀ t ∈ Ioo 0 T, Y t ∈ Ioo 0 1)
    (hY : ∀ c ∈ Ioo 0 T, ∀ d ∈ Ioo 0 T, c < d → AbsolutelyContinuousOnInterval Y c d)
    (hv : ∀ᵐ t, t ∈ Ioo 0 T → 0 ≤ v t)
    (hmeas : AEStronglyMeasurable (fun t => S t * v t) (volume.restrict (Ioo 0 T)))
    (hb : ∀ᵐ t, t ∈ Ioo 0 T → Bounds (X t) (Y t) (G t / S t * deriv X t)
      (G t / S t * deriv Y t) (v t)) :
    IntervalIntegrable (fun t => S t * v t) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, S t * v t) ≤ Real.sqrt (2 / 5) := by
  have hM := hT.trans hTM
  obtain ⟨hac, hm, hrange, hd⟩ := tail_integral hM hS hnorm hG
  have hsub : Ioo 0 T ⊆ Ioo 0 M := Ioo_subset_Ioo le_rfl hTM
  have hsub' : Ioo 0 T ⊆ Icc 0 M := hsub.trans Ioo_subset_Icc_self
  have hs : ∀ t ∈ Ioo 0 T, 0 < S t := fun t ht => hS t (hsub ht)
  refine integral_cost hT ?_ (fun c hc d hd' hcd => controlled_of_ac hcd.le (hY c hc d hd' hcd))
    ?_ hy hs (fun t ht => hrange t (hsub' ht)) (hm.mono hsub') ?_ hv hmeas hb
  · intro c hc d hd' hcd
    have hcd' : Icc c d ⊆ Ioo 0 T :=
      fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd'.2⟩
    exact controlled_of_survival hcd.le
      (hac.mono (by rw [uIcc_of_le hcd.le, uIcc_of_le hM]; exact hcd'.trans hsub'))
      (fun t ht => (hrange t (hsub' (hcd' ht))).1) (fun t ht => hs t (hcd' ht))
      (hSm.mono hcd') (fun t ht => hp₀ t (hcd' ht)) (hp.mono hcd')
      (fun t ht => hX t (hcd' ht))
  · intro t ht
    refine ⟨hx t ht, ?_⟩
    rw [hX t ht]
    exact sub_le_self _ (mul_nonneg (div_nonneg (hrange t (hsub' ht)).1 (hs t ht).le) (hp₀ t ht))
  · filter_upwards [hd] with t ht ht' using ht (hsub ht')

end Survival


section MomentBounds

/-- Speed in terms of the derivative of the mean and the nonnegative
trace correction `c`. -/
def speed (r m' c : ℝ) := r * max (-m' - c) 0

theorem speed_nonneg {r : ℝ} (hr : 0 ≤ r) (m' c : ℝ) : 0 ≤ speed r m' c :=
  mul_nonneg hr (le_max_right _ _)

/-- Scale the two moment inequalities. The sign of the variance derivative
at `x = 1` follows from the separate first-order inequality `y' ≤ p y`. -/
theorem Bounds.of_moments {r p p' m' c y' x' : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hx : x = 1 - r * p)
    (hdx : r * x' = x * (1 - x) - r ^ 2 * p')
    (h₁ : (m' + c) ^ 2 ≤ (1 - y) * p')
    (h₂ : m' ^ 2 ≤ p * (p * y - y')) (h₃ : y' ≤ p * y) :
    Bounds x y (r * x') (r * y') (speed r m' c) := by
  have hs₁ : max (-m' - c) 0 ^ 2 ≤ (m' + c) ^ 2 := by
    rcases le_total (-m' - c) 0 with h | h
    · rw [max_eq_right h, sq, zero_mul]
      exact sq_nonneg _
    · rw [max_eq_left h]
      exact le_of_eq (by ring)
  have hs₂ : max (-m' - c) 0 ^ 2 ≤ m' ^ 2 := by
    rcases le_total (-m' - c) 0 with h | h
    · rw [max_eq_right h, sq, zero_mul]
      exact sq_nonneg _
    · rw [max_eq_left h, ← neg_sq m']
      exact pow_le_pow_left₀ h (by linarith) _
  constructor
  · unfold speed
    rw [mul_pow, hdx]
    apply (mul_le_mul_of_nonneg_left (hs₁.trans h₁) (sq_nonneg r)).trans
    exact le_of_eq (by ring)
  · unfold speed
    rw [mul_pow, hx]
    apply (mul_le_mul_of_nonneg_left (hs₂.trans h₂) (sq_nonneg r)).trans
    exact le_of_eq (by ring)
  · intro h
    have he : r * p = 0 := by linarith only [hx, h]
    apply (mul_le_mul_of_nonneg_left h₃ hr).trans
    rw [← mul_assoc, he, zero_mul]

/-- The quotient rule for residual life. -/
theorem hasDerivAt_residual {G S : ℝ → ℝ} {t p : ℝ}
    (hs : 0 < S t) (hg : HasDerivAt G (-S t) t)
    (hd : HasDerivAt S (-p * S t) t) :
    HasDerivAt (fun u => G u / S u) (-(1 - G t / S t * p)) t := by
  convert hg.fun_div hd hs.ne' using 1
  field_simp
  ring

/-- The scaled derivative identity for `x = 1 - r p`. -/
theorem residual_drift {r p : ℝ → ℝ} {t p' : ℝ}
    (hr : HasDerivAt r (-(1 - r t * p t)) t) (hp : HasDerivAt p p' t) :
    r t * deriv (fun u => 1 - r u * p u) t =
      (1 - r t * p t) * (1 - (1 - r t * p t)) - r t ^ 2 * p' := by
  rw [((hr.fun_mul hp).const_sub 1).deriv]
  ring

/-- The unscaled moment hypotheses imply both scaled bounds a.e.
The derivative of `p` only enters through its a.e. ordinary value. -/
theorem ae_bounds_of_moments {G S p Y m c : ℝ → ℝ} {U : Set ℝ}
    (ho : IsOpen U) (hS : ∀ t ∈ U, 0 < S t) (hG : ∀ t ∈ U, 0 ≤ G t)
    (hg : ∀ᵐ t, t ∈ U → HasDerivAt G (-S t) t)
    (hs : ∀ᵐ t, t ∈ U → HasDerivAt S (-(p t) * S t) t)
    (hp : MonotoneOn p U)
    (hc : ∀ᵐ t, t ∈ U → 0 ≤ c t)
    (h₁ : ∀ᵐ t, t ∈ U → (deriv m t + c t) ^ 2 ≤ (1 - Y t) * deriv p t)
    (h₂ : ∀ᵐ t, t ∈ U → deriv m t ^ 2 ≤ p t * (p t * Y t - deriv Y t))
    (h₃ : ∀ᵐ t, t ∈ U → deriv Y t ≤ p t * Y t) :
    ∀ᵐ t, t ∈ U →
      Bounds (1 - G t / S t * p t) (Y t)
        (G t / S t * deriv (fun u => 1 - G u / S u * p u) t)
        (G t / S t * deriv Y t) (speed (G t / S t) (deriv m t) (c t)) := by
  filter_upwards [hg, hs, hp.ae_differentiableWithinAt_of_mem, hc, h₁, h₂, h₃]
    with t hgt hst hpt hct h₁t h₂t h₃t ht
  have hr := hasDerivAt_residual (hS t ht) (hgt ht) (hst ht)
  have hdp := ((hpt ht).differentiableAt (ho.mem_nhds ht)).hasDerivAt
  exact Bounds.of_moments (div_nonneg (hG t ht) (hS t ht).le) (hct ht) rfl
    (residual_drift hr hdp) (h₁t ht) (h₂t ht) (h₃t ht)

end MomentBounds


/-- Sharp integrated estimate in the original variables, before scaling
the two moment inequalities. Here `c` is the trace correction
`2 p tr(C) / (h b)`. The only measurability assumption concerns `c`. -/
theorem integral_cost_of_moments {M T : ℝ} {S G p Y m c : ℝ → ℝ}
    (hT : 0 ≤ T) (hTM : T ≤ M)
    (hS : ∀ t ∈ Ioo 0 M, 0 < S t) (hSm : AntitoneOn S (Ioo 0 T))
    (hnorm : (∫ t in (0 : ℝ)..M, S t) = 1)
    (hG : ∀ t, G t = ∫ u in t..M, S u)
    (hp₀ : ∀ t ∈ Ioo 0 T, 0 ≤ p t) (hp : MonotoneOn p (Ioo 0 T))
    (hs : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt S (-(p t) * S t) t)
    (hx : ∀ t ∈ Ioo 0 T, 0 < 1 - G t / S t * p t)
    (hy : ∀ t ∈ Ioo 0 T, Y t ∈ Ioo 0 1)
    (hY : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, a < b → AbsolutelyContinuousOnInterval Y a b)
    (hcm : AEMeasurable c (volume.restrict (Ioo 0 T)))
    (hc : ∀ᵐ t, t ∈ Ioo 0 T → 0 ≤ c t)
    (h₁ : ∀ᵐ t, t ∈ Ioo 0 T → (deriv m t + c t) ^ 2 ≤ (1 - Y t) * deriv p t)
    (h₂ : ∀ᵐ t, t ∈ Ioo 0 T → deriv m t ^ 2 ≤ p t * (p t * Y t - deriv Y t))
    (h₃ : ∀ᵐ t, t ∈ Ioo 0 T → deriv Y t ≤ p t * Y t) :
    IntervalIntegrable (fun t => S t * speed (G t / S t) (deriv m t) (c t)) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, S t * speed (G t / S t) (deriv m t) (c t)) ≤
        Real.sqrt (2 / 5) := by
  have hM := hT.trans hTM
  obtain ⟨hac, _, hrange, hd⟩ := tail_integral hM hS hnorm hG
  have hsub : Ioo 0 T ⊆ Ioo 0 M := Ioo_subset_Ioo le_rfl hTM
  have hsub' := hsub.trans Ioo_subset_Icc_self
  have hst : ∀ t ∈ Ioo 0 T, 0 < S t := fun t ht => hS t (hsub ht)
  have hgt : ∀ t ∈ Ioo 0 T, 0 ≤ G t := fun t ht => (hrange t (hsub' ht)).1
  have hd' : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt G (-S t) t := by
    filter_upwards [hd] with t ht ht' using ht (hsub ht')
  have hb := ae_bounds_of_moments isOpen_Ioo hst hgt hd' hs hp hc h₁ h₂ h₃
  refine integral_cost_of_survival hT hTM hS hSm hnorm hG hp₀ hp (fun _ _ => rfl)
    hx hy hY ?_ ?_ hb
  · filter_upwards with t ht
    exact speed_nonneg (div_nonneg (hgt t ht) (hst t ht).le) _ _
  · have hgm : AEMeasurable G (volume.restrict (Ioo 0 T)) := (hac.continuousOn.mono
      (show Ioo 0 T ⊆ uIcc 0 M by rw [uIcc_of_le hM]; exact hsub')).aemeasurable measurableSet_Ioo
    have hm : AEMeasurable (fun t => max (-deriv m t - c t) 0) (volume.restrict (Ioo 0 T)) :=
      ((measurable_deriv m).aemeasurable.neg.sub hcm).max aemeasurable_const
    apply (hgm.mul hm).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := hst t ht
    change G t * max (-deriv m t - c t) 0 = S t * (G t / S t * max (-deriv m t - c t) 0)
    field_simp


/-- The initial sublevel interval, with either choice for its right
endpoint. The statement includes empty and degenerate sublevel sets. -/
theorem initial_interval {M : ℝ} {V : ℝ → ℝ} (hM : 0 ≤ M)
    (hV : MonotoneOn V (Ico 0 M)) (L : ℝ) :
    ∃ T ∈ Icc 0 M,
      Ioo 0 T ⊆ {t ∈ Ico 0 M | V t ≤ L} ∧ {t ∈ Ico 0 M | V t ≤ L} ⊆ Icc 0 T := by
  let E := {t ∈ Ico 0 M | V t ≤ L}
  let U := insert (0 : ℝ) E
  have hU : BddAbove U := by
    refine ⟨M, ?_⟩
    rintro t (rfl | ht)
    · exact hM
    · exact ht.1.2.le
  have h₀ : 0 ∈ U := mem_insert _ _
  have hsup : sSup U ≤ M := by
    apply csSup_le ⟨0, h₀⟩
    rintro t (rfl | ht)
    · exact hM
    · exact ht.1.2.le
  refine ⟨sSup U, ⟨le_csSup hU h₀, hsup⟩, ?_, ?_⟩
  · intro t ht
    have htM : t ∈ Ico 0 M := ⟨ht.1.le, ht.2.trans_le hsup⟩
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup (show U.Nonempty from ⟨0, h₀⟩) ht.2
    rcases hu with rfl | hu
    · exact (ht.1.asymm htu).elim
    exact ⟨htM, (hV htM hu.1 htu.le).trans hu.2⟩
  · intro t ht
    exact ⟨ht.1.1, le_csSup hU (mem_insert_of_mem _ ht)⟩

/-- Transfer an estimate for interior intervals to a set integral on the
actual initial sublevel set. -/
theorem setIntegral_initial_interval {M L K : ℝ} {W V : ℝ → ℝ}
    (hM : 0 ≤ M) (hV : MonotoneOn V (Ico 0 M))
    (h : ∀ T ∈ Icc 0 M, Ioo 0 T ⊆ {t ∈ Ico 0 M | V t ≤ L} →
      IntervalIntegrable W volume 0 T ∧ (∫ t in (0 : ℝ)..T, W t) ≤ K) :
    IntegrableOn W {t ∈ Ico 0 M | V t ≤ L} ∧
      (∫ t in {t ∈ Ico 0 M | V t ≤ L}, W t) ≤ K := by
  obtain ⟨T, hT, hsub, hsup⟩ := initial_interval hM hV L
  obtain ⟨hi, hle⟩ := h T hT hsub
  have he : {t ∈ Ico 0 M | V t ≤ L} =ᵐ[volume] Ioo 0 T := by
    filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := T)] with t ht
    exact ⟨fun h => ht.mpr (hsup h), fun h => hsub h⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.1] at hi
  rw [intervalIntegral.integral_of_le hT.1, integral_Ioc_eq_integral_Ioo] at hle
  unfold IntegrableOn at hi ⊢
  rw [Measure.restrict_congr_set he]
  exact ⟨hi, hle⟩


/-- The set integral at the end of “Combining the bounds”. The regularity
and moment conditions need only hold in the interior of the initial interval. -/
theorem setIntegral_cost {M L : ℝ} {S G V p Y m c : ℝ → ℝ}
    (hM : 0 ≤ M) (hV : MonotoneOn V (Ico 0 M))
    (hS : ∀ t ∈ Ioo 0 M, 0 < S t) (hSm : AntitoneOn S (Ioo 0 M))
    (hnorm : (∫ t in (0 : ℝ)..M, S t) = 1)
    (hG : ∀ t, G t = ∫ u in t..M, S u)
    (hp₀ : ∀ t ∈ Ioo 0 M, 0 ≤ p t) (hp : MonotoneOn p (Ioo 0 M))
    (hs : ∀ᵐ t, t ∈ Ioo 0 M → HasDerivAt S (-(p t) * S t) t)
    (hx : ∀ t ∈ Ioo 0 M, 0 < 1 - G t / S t * p t)
    (hy : ∀ t ∈ interior {u ∈ Ico 0 M | V u ≤ L}, Y t ∈ Ioo 0 1)
    (hY : ∀ a ∈ interior {u ∈ Ico 0 M | V u ≤ L},
      ∀ b ∈ interior {u ∈ Ico 0 M | V u ≤ L}, a < b → AbsolutelyContinuousOnInterval Y a b)
    (hcm : AEMeasurable c (volume.restrict (interior {u ∈ Ico 0 M | V u ≤ L})))
    (hc : ∀ᵐ t, t ∈ interior {u ∈ Ico 0 M | V u ≤ L} → 0 ≤ c t)
    (h₁ : ∀ᵐ t, t ∈ interior {u ∈ Ico 0 M | V u ≤ L} →
      (deriv m t + c t) ^ 2 ≤ (1 - Y t) * deriv p t)
    (h₂ : ∀ᵐ t, t ∈ interior {u ∈ Ico 0 M | V u ≤ L} →
      deriv m t ^ 2 ≤ p t * (p t * Y t - deriv Y t))
    (h₃ : ∀ᵐ t, t ∈ interior {u ∈ Ico 0 M | V u ≤ L} → deriv Y t ≤ p t * Y t) :
    IntegrableOn (fun t => S t * speed (G t / S t) (deriv m t) (c t))
        {t ∈ Ico 0 M | V t ≤ L} ∧
      (∫ t in {t ∈ Ico 0 M | V t ≤ L}, S t * speed (G t / S t) (deriv m t) (c t)) ≤
        Real.sqrt (2 / 5) := by
  apply setIntegral_initial_interval hM hV
  intro T hT hsub
  have h₀ : Ioo 0 T ⊆ Ioo 0 M := Ioo_subset_Ioo le_rfl hT.2
  have hi := interior_maximal hsub isOpen_Ioo
  refine integral_cost_of_moments hT.1 hT.2 hS (hSm.mono h₀) hnorm hG
    (fun t ht => hp₀ t (h₀ ht)) (hp.mono h₀) ?_ (fun t ht => hx t (h₀ ht))
    (fun t ht => hy t (hi ht)) (fun a ha b hb => hY a (hi ha) b (hi hb))
    (hcm.mono_measure (Measure.restrict_mono hi le_rfl)) ?_ ?_ ?_ ?_
  · filter_upwards [hs] with t ht ht' using ht (h₀ ht')
  · filter_upwards [hc] with t ht ht' using ht (hi ht')
  · filter_upwards [h₁] with t ht ht' using ht (hi ht')
  · filter_upwards [h₂] with t ht ht' using ht (hi ht')
  · filter_upwards [h₃] with t ht ht' using ht (hi ht')

