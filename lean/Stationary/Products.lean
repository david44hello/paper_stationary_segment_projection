-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

/-!
# One planar block and m equal interval blocks

Section 7 of the threshold paper. The four coefficients are those of
`det (I + u G) = 1 + a u + b u²` and `zᵀ adj (I + u G) z = c + d u`.
The variable `s` runs over the compactified length interval [0,1].
-/

noncomputable section
open Filter Set Topology

namespace Stationary.Products

/-- Coefficients `(a,b,c,d)` in the planar determinant and adjugate form. -/
abbrev Coeff := ℝ × ℝ × ℝ × ℝ

/-- The common weight of the planar factor and each interval. -/
def q (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem q_pos (m : ℕ) : 0 < q m := by unfold q; positivity

theorem q_mul (m : ℕ) : q m * (m + 1 : ℝ) = 1 :=
  one_div_mul_cancel (by positivity)

/-- Five real parameters. For bounded coefficient sequences, `tendsto_scale` shows
that all five entries produced by `scale` tend to zero. -/
abbrev Param := ℝ × Coeff

def scale (m : ℕ) (v : Coeff) : Param :=
  (q m, q m * v.1, q m ^ 2 * v.2.1, q m * v.2.2.1, q m ^ 2 * v.2.2.2)

/-- Interval determinant. -/
def L (t : Param) (s : ℝ) : ℝ := 1 + 2 * t.1 * s

/-- Planar determinant at the scaled argument. -/
def D (t : Param) (s : ℝ) : ℝ := 1 + t.2.1 * s + t.2.2.1 * s ^ 2

/-- After removing the common factors, the adjugate term has one more weight. -/
def R (t : Param) (s : ℝ) : ℝ :=
  (1 - t.1) * D t s + L t s * (t.2.2.2.1 + t.2.2.2.2 * s)

/-- The factor of degree at most five in the length variable. -/
def P (t : Param) (s : ℝ) : ℝ :=
  (1 - s) ^ 2 * L t s * D t s + s ^ 2 * (3 - 2 * s) * t.1 * R t s

/-- Normalized invariant for the product with `m ≥ 1` intervals. -/
def F (m : ℕ) (v : Coeff) (s : ℝ) : ℝ :=
  L (scale m v) s ^ (m - 1) * P (scale m v) s

@[simp] theorem F_zero (m : ℕ) (v : Coeff) : F m v 0 = 1 := by
  simp [F, L, P, D]

@[simp] theorem P_limit (s : ℝ) : P 0 s = (1 - s) ^ 2 := by
  simp [P, D, L]

/-- The derivative with a positive power of the interval determinant removed. -/
def H (t : Param) (s : ℝ) : ℝ :=
  2 * (1 - 2 * t.1) * P t s + L t s * deriv (P t) s

theorem smooth_partial {f : Param → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry f)) :
    ContDiff ℝ n (fun x : Param × ℝ => deriv (f x.1) x.2) := by
  simp only [deriv]
  exact ContDiff.fderiv_apply (f := fun x : Param × ℝ => f x.1)
    (g := Prod.snd) (k := fun _ => (1 : ℝ))
    (hf.comp (by fun_prop :
      ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun x : (Param × ℝ) × ℝ => (x.1.1, x.2))))
    contDiff_snd contDiff_const le_rfl

theorem smooth_P : ContDiff ℝ 2 (Function.uncurry P) := by
  unfold Function.uncurry P R D L
  fun_prop

theorem smooth_H : ContDiff ℝ 1 (Function.uncurry H) := by
  have hd := smooth_partial (n := 1) (f := P) (by norm_num; exact smooth_P)
  have hp : ContDiff ℝ 1 (fun x : Param × ℝ => P x.1 x.2) :=
    smooth_P.of_le (by norm_num)
  unfold Function.uncurry H L
  exact (ContDiff.mul (by fun_prop) hp).add ((show ContDiff ℝ 1
    (fun x : Param × ℝ => 1 + 2 * x.1.1 * x.2) by fun_prop).mul hd)

theorem continuous_H (t : Param) : Continuous (H t) :=
  smooth_H.continuous.comp (continuous_const.prodMk continuous_id)

theorem deriv_P_zero (t : Param) : deriv (P t) 0 = -2 + 2 * t.1 + t.2.1 := by
  have hx := hasDerivAt_id' (0 : ℝ)
  have hl : HasDerivAt (L t) (2 * t.1 * 1) 0 :=
    (hx.const_mul (2 * t.1)).const_add 1
  have hd := ((hx.const_mul t.2.1).const_add 1).add ((hx.pow 2).const_mul t.2.2.1)
  have hr : DifferentiableAt ℝ (R t) 0 := by unfold R D L; fun_prop
  have h := (((((hx.const_sub 1).pow 2).mul hl).mul hd).add
    (((hx.pow 2).mul ((hx.const_mul 2).const_sub 3)).mul_const t.1 |>.mul hr.hasDerivAt))
  refine h.deriv.trans ?_
  simp [L]

theorem H_zero (t : Param) : H t 0 = t.2.1 - 2 * t.1 := by
  unfold H
  rw [deriv_P_zero]
  simp [P, D, L]
  ring

theorem H_limit (s : ℝ) : H 0 s = -2 * s * (1 - s) := by
  have h : P 0 = fun x : ℝ => (1 - x) ^ 2 := funext P_limit
  unfold H
  rw [h, (((hasDerivAt_id' s).const_sub 1).fun_pow 2).deriv]
  simp [L]
  ring

theorem deriv_H_limit (s : ℝ) : deriv (H 0) s = -2 + 4 * s := by
  rw [show H 0 = _ from funext H_limit]
  have hx := hasDerivAt_id' s
  rw [((hx.const_mul (-2)).fun_mul (hx.const_sub 1)).deriv]
  ring


theorem L_pos {m : ℕ} {v : Coeff} {s : ℝ} (hs : 0 ≤ s) : 0 < L (scale m v) s := by
  have := q_pos m
  simp only [L, scale]
  positivity

theorem continuous_F (m : ℕ) (v : Coeff) : Continuous (F m v) :=
  Continuous.mul (by unfold L; fun_prop)
    (smooth_P.continuous.comp (continuous_const.prodMk continuous_id))

theorem hasDerivAt_F {m : ℕ} (hm : 2 ≤ m) (v : Coeff) (s : ℝ) :
    HasDerivAt (F m v) (L (scale m v) s ^ (m - 2) * H (scale m v) s) s := by
  let t := scale m v
  have hl : HasDerivAt (L t) (2 * t.1 * 1) s :=
    ((hasDerivAt_id' s).const_mul (2 * t.1)).const_add 1
  have hp : DifferentiableAt ℝ (P t) s := by unfold P R L D; fun_prop
  have hw : ((m - 1 : ℕ) : ℝ) * t.1 = 1 - 2 * t.1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    change (m - 1 : ℝ) * q m = 1 - 2 * q m
    linarith [q_mul m]
  convert (hl.fun_pow (m - 1)).fun_mul hp.hasDerivAt using 1
  · rfl
  change L t s ^ (m - 2) * H t s = _
  rw [Nat.sub_sub, show 1 + 1 = (2 : ℕ) by rfl, show L t s ^ (m - 1) =
    L t s ^ (m - 2) * L t s by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]]
  unfold H
  rw [← hw]
  ring

theorem hasDerivAt_F_zero {m : ℕ} (hm : 2 ≤ m) (v : Coeff) :
    HasDerivAt (F m v) (q m * (v.1 - 2)) 0 := by
  convert hasDerivAt_F hm v 0 using 1
  rw [H_zero]
  simp [scale, L]
  ring

theorem eventually_strictAnti_H :
    ∀ᶠ t : Param in 𝓝 0, StrictAntiOn (H t) (Icc 0 (1 / 4)) := by
  have hd := (smooth_partial (n := 0) (f := H) (by simpa using smooth_H)).continuous
  have he : ∀ᶠ t : Param in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) (1/4), deriv (H t) s < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    apply hd.continuousAt.eventually (gt_mem_nhds _)
    simp only [deriv_H_limit]
    linarith [hs.2]
  filter_upwards [he] with t ht
  exact strictAntiOn_of_deriv_neg (convex_Icc ..) (continuous_H t).continuousOn
    (fun s hs => ht s (interior_subset hs))

theorem eventually_H_neg :
    ∀ᶠ t : Param in 𝓝 0, H t (1 / 4) < 0 := by
  have h : Continuous (fun t => H t (1 / 4)) :=
    smooth_H.continuous.comp (continuous_id.prodMk continuous_const)
  exact h.continuousAt.eventually (gt_mem_nhds (by simp only [H_limit]; norm_num))


theorem profile_lt_one {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    Real.exp (2 * s) * (1 - s) ^ 2 < 1 := by
  have hb : 1 - s < Real.exp (-s) := by
    simpa only [sub_eq_neg_add] using Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne')
  calc
    _ < Real.exp (2 * s) * Real.exp (-s) ^ 2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb (sub_nonneg.mpr hs') (by decide))
        (Real.exp_pos _)
    _ = 1 := by rw [sq, ← Real.exp_add, ← Real.exp_add, show 2*s + (-s + -s) = 0 by ring,
                     Real.exp_zero]

theorem interval_pow_bound (m : ℕ) (v : Coeff) {s : ℝ} (hs : 0 ≤ s) :
    L (scale m v) s ^ (m - 1) ≤ Real.exp (2 * s) := by
  have h1 : 1 ≤ L (scale m v) s := by
    have := q_pos m
    simp only [L, scale, le_add_iff_nonneg_right]
    positivity
  refine (pow_le_pow_right₀ h1 (by omega : m - 1 ≤ m + 1)).trans ?_
  rw [show L (scale m v) s = 1 + 2 * s / ((m + 1 : ℕ) : ℝ) by
    simp only [L, scale, q, Nat.cast_add, Nat.cast_one]; ring]
  exact Real.one_add_div_pow_le_exp ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (by positivity))

theorem eventually_away {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : Param in 𝓝 0, ∀ s ∈ Icc a 1, Real.exp (2 * s) * P t s < 1 := by
  have hc : Continuous (fun x : Param × ℝ => Real.exp (2 * x.2) * P x.1 x.2) :=
    Continuous.mul (by fun_prop) smooth_P.continuous
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  exact hc.continuousAt.eventually (gt_mem_nhds (by
    simp only [P_limit]
    exact profile_lt_one (ha.trans_le hs.1) hs.2))


theorem eventually_F_lt_one {v : ℕ → Coeff}
    (h : Tendsto (fun m => scale m (v m)) atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ s ∈ Icc a 1, F m (v m) s < 1 := by
  filter_upwards [h.eventually (eventually_away ha)] with m hm s hs
  have h0 := (ha.trans_le hs.1).le
  unfold F
  rcases le_total 0 (P (scale m (v m)) s) with hp | hp
  · exact (mul_le_mul_of_nonneg_right (interval_pow_bound m (v m) h0) hp).trans_lt (hm s hs)
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (L_pos h0).le _) hp).trans_lt zero_lt_one

/-- A stationary point that strictly beats every other length, including the quotient. -/
def Peak (f : ℝ → ℝ) (s : ℝ) : Prop :=
  s ∈ Ioo 0 1 ∧ HasDerivAt f 0 s ∧ ∀ x ∈ Icc (0 : ℝ) 1, x ≠ s → f x < f s

theorem Peak.unique {f : ℝ → ℝ} {s r : ℝ} (hs : Peak f s) (hr : Peak f r) : s = r := by
  by_contra h
  exact (hs.2.2 r (Ioo_subset_Icc_self hr.1) (Ne.symm h)).asymm
    (hr.2.2 s (Ioo_subset_Icc_self hs.1) h)

theorem peak_of_sign {m : ℕ} {v : Coeff} (hm : 2 ≤ m)
    (h0 : 0 < H (scale m v) 0) (h1 : H (scale m v) (1 / 4) < 0)
    (hanti : StrictAntiOn (H (scale m v)) (Icc 0 (1/4)))
    (haway : ∀ s ∈ Icc (1/4 : ℝ) 1, F m v s < 1) :
    ∃ s, Peak (F m v) s := by
  obtain ⟨s, hs, hz⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1/4)
    (continuous_H (scale m v)).continuousOn (show 0 ∈ Ioo _ _ from ⟨h1, h0⟩)
  have hs' := Ioo_subset_Icc_self hs
  have hleft : StrictMonoOn (F m v) (Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (continuous_F m v).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_F hm v x).deriv]
    apply mul_pos (pow_pos (L_pos hx.1.le) _)
    exact hz ▸ hanti ⟨hx.1.le, (hx.2.trans hs.2).le⟩ hs' hx.2
  have hright : StrictAntiOn (F m v) (Icc s (1/4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (continuous_F m v).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_F hm v x).deriv]
    apply mul_neg_of_pos_of_neg (pow_pos (L_pos (hs.1.trans hx.1).le) _)
    exact hz ▸ hanti hs' ⟨(hs.1.trans hx.1).le, hx.2.le⟩ hx.1
  refine ⟨s, ⟨hs.1, hs.2.trans (by norm_num)⟩, ?_, ?_⟩
  · simpa only [hz, mul_zero] using hasDerivAt_F hm v s
  intro x hx hxs
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · exact hleft ⟨hx.1, hlt.le⟩ (right_mem_Icc.mpr hs.1.le) hlt
  rcases le_total x (1/4) with hx' | hx'
  · exact hright (left_mem_Icc.mpr hs.2.le) ⟨hgt.le, hx'⟩ hgt
  · have h := hleft (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
    rw [F_zero] at h
    exact (haway x ⟨hx', hx.2⟩).trans h

theorem eventually_peak {v : ℕ → Coeff}
    (h : Tendsto (fun m => scale m (v m)) atTop (𝓝 0))
    (hp : ∀ᶠ m in atTop, 2 < (v m).1) :
    ∀ᶠ m in atTop, ∃! s, Peak (F m (v m)) s := by
  filter_upwards [eventually_ge_atTop 2, hp, h.eventually eventually_H_neg,
    h.eventually eventually_strictAnti_H, eventually_F_lt_one h (by norm_num : (0 : ℝ) < 1/4)]
      with m hm hpm hneg hanti haway
  have h0 : 0 < H (scale m (v m)) 0 := by
    rw [H_zero]
    simp only [scale, sub_pos]
    rw [mul_comm 2]
    exact mul_lt_mul_of_pos_left hpm (q_pos m)
  obtain ⟨s, hs⟩ := peak_of_sign hm h0 hneg hanti haway
  exact ⟨s, hs, fun _ hr => hr.unique hs⟩


theorem tendsto_q : Tendsto q atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Uniform boundedness suffices. No convergence of the unscaled coefficients is needed. -/
theorem tendsto_scale {v : ℕ → Coeff} (hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ v)) :
    Tendsto (fun m => scale m (v m)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  have h : ∀ᶠ m in atTop, ‖v m‖ ≤ C := hC
  simp only [Prod.norm_def, max_le_iff] at h
  have hq2 : Tendsto (fun m => q m ^ 2) atTop (𝓝 0) := by simpa using tendsto_q.pow 2
  refine tendsto_q.prodMk_nhds ((tendsto_q.zero_mul_isBoundedUnder_le ?_).prodMk_nhds
    ((hq2.zero_mul_isBoundedUnder_le ?_).prodMk_nhds
      ((tendsto_q.zero_mul_isBoundedUnder_le ?_).prodMk_nhds
        (hq2.zero_mul_isBoundedUnder_le ?_))))
  · exact isBoundedUnder_of_eventually_le (a := C) (h.mono fun _ hx => hx.1)
  · exact isBoundedUnder_of_eventually_le (a := C) (h.mono fun _ hx => hx.2.1)
  · exact isBoundedUnder_of_eventually_le (a := C) (h.mono fun _ hx => hx.2.2.1)
  · exact isBoundedUnder_of_eventually_le (a := C) (h.mono fun _ hx => hx.2.2.2)

theorem tendsto_peak {v : ℕ → Coeff} {s : ℕ → ℝ}
    (h : Tendsto (fun m => scale m (v m)) atTop (𝓝 0))
    (hp : ∀ᶠ m in atTop, Peak (F m (v m)) (s m)) :
    Tendsto s atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact hp.mono fun _ hm => ha.trans hm.1.1
  intro a ha
  filter_upwards [hp, eventually_F_lt_one h ha] with m hm hw
  by_contra! hle
  have hgt := hm.2.2 0 (left_mem_Icc.mpr zero_le_one) hm.1.1.ne
  rw [F_zero] at hgt
  exact hgt.asymm (hw _ ⟨hle, hm.1.2.le⟩)

theorem tendsto_interval_pow (v : ℕ → Coeff) {s : ℕ → ℝ} {x : ℝ}
    (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun m => L (scale m (v m)) (s m) ^ (m - 1)) atTop (𝓝 (Real.exp (2 * x))) := by
  let g (m : ℕ) := 2 * q m * s m
  have hg : Tendsto (fun m : ℕ => (m : ℝ) * g m) atTop (𝓝 (2 * x)) := by
    have hu : Tendsto (fun m => 2 * (1 - q m) * s m) atTop (𝓝 (2 * x)) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_q)).mul hs
    apply hu.congr'
    filter_upwards with m
    dsimp [g]
    linear_combination -2 * s m * (q_mul m)
  have hL : Tendsto (fun m => 1 + g m) atTop (𝓝 1) := by
    simpa [g] using (((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_q).mul hs).const_add 1
  have hpow := (Real.tendsto_one_add_pow_exp_of_tendsto hg).div hL one_ne_zero
  rw [div_one] at hpow
  apply hpow.congr'
  filter_upwards [eventually_ge_atTop 1, hL.eventually_ne one_ne_zero] with m hm hn
  change (1 + g m) ^ m / (1 + g m) = (1 + g m) ^ (m - 1)
  rw [div_eq_iff hn, ← pow_succ, Nat.sub_add_cancel hm]

/-- Convergence also holds along moving lengths. -/
theorem tendsto_F {v : ℕ → Coeff} {s : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun m => scale m (v m)) atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun m => F m (v m) (s m)) atTop (𝓝 (Real.exp (2*x) * (1-x)^2)) := by
  rw [← P_limit]
  exact (tendsto_interval_pow v hs).mul (smooth_P.continuous.continuousAt.tendsto.comp
    (h.prodMk_nhds hs))

theorem endpoint_eq (m : ℕ) (v : Coeff) :
    (m + 2 : ℝ) * F m v 1 =
      L (scale m v) 1 ^ (m - 1) * ((1 + q m) * R (scale m v) 1) := by
  unfold F P
  rw [show (scale m v).1 = q m from rfl]
  linear_combination (L (scale m v) 1 ^ (m - 1) * R (scale m v) 1) * (q_mul m)

/-- Here n=m+2. The coefficient of the quotient is e²/n. -/
theorem tendsto_endpoint {v : ℕ → Coeff}
    (h : Tendsto (fun m => scale m (v m)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (m + 2 : ℝ) * F m (v m) 1) atTop (𝓝 (Real.exp 2)) := by
  have hR : Tendsto (fun m => R (scale m (v m)) 1) atTop (𝓝 1) := by
    have hc : Continuous (fun t => R t 1) := by unfold R D L; fun_prop
    simpa [Function.comp_def, R, D, L] using hc.continuousAt.tendsto.comp h
  simp only [endpoint_eq]
  simpa using (tendsto_interval_pow v (tendsto_const_nhds (x := (1 : ℝ)))).mul
    ((tendsto_q.const_add 1).mul hR)


/-- A positive scaling of the entire profile preserves a strict stationary maximum. -/
theorem Peak.mul_congr {f g : ℝ → ℝ} {s c : ℝ} (hs : Peak f s) (hc : 0 < c)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, g x = c * f x) : Peak g s := by
  refine ⟨hs.1, ?_, ?_⟩
  · have hd := hs.2.1.const_mul c
    rw [mul_zero] at hd
    exact hd.congr_of_eventuallyEq (eventually_of_mem
      (Icc_mem_nhds hs.1.1 hs.1.2) he)
  intro x hx hne
  rw [he x hx, he s (Ioo_subset_Icc_self hs.1)]
  exact mul_lt_mul_of_pos_left (hs.2.2 x hx hne) hc

/-- Peak, length, value and ratio asymptotics for a scalar profile `J` and selected
lengths `s`. For the zonotopes in `ProductsBody.lean`, the values at 0 and 1
are the invariants of the original body and the quotient, respectively. -/
structure Lower (J : ℕ → ℝ → ℝ) (s : ℕ → ℝ) : Prop where
  peaks : ∀ᶠ m in atTop, Peak (J m) (s m)
  lengths : Tendsto s atTop (𝓝 0)
  values : Tendsto (fun m => J m (s m)) atTop (𝓝 1)
  quotients : Tendsto (fun m : ℕ => (m + 2 : ℝ) * J m 1) atTop (𝓝 (Real.exp 2))
  ratio : Asymptotics.IsEquivalent atTop (fun m => J m (s m) / J m 1)
    (fun m : ℕ => (m + 2 : ℝ) / Real.exp 2)

theorem Lower.unique_peaks {J : ℕ → ℝ → ℝ} {s : ℕ → ℝ} (h : Lower J s) :
    ∀ᶠ m in atTop, ∃! x, Peak (J m) x :=
  h.peaks.mono fun m hm => ⟨s m, hm, fun _ hr => hr.unique hm⟩

theorem ratio_equivalent {J : ℕ → ℝ → ℝ} {s : ℕ → ℝ}
    (hv : Tendsto (fun m => J m (s m)) atTop (𝓝 1))
    (he : Tendsto (fun m : ℕ => (m + 2 : ℝ) * J m 1) atTop (𝓝 (Real.exp 2))) :
    Asymptotics.IsEquivalent atTop (fun m => J m (s m) / J m 1)
      (fun m : ℕ => (m + 2 : ℝ) / Real.exp 2) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht := (hv.mul_const (Real.exp 2)).div he (Real.exp_pos _).ne'
  rw [one_mul, div_self (Real.exp_pos _).ne'] at ht
  apply ht.congr'
  filter_upwards with m
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring


/-- General analytic statement. Only the *scaled* coefficients must go to zero.
The equality for the actual invariant is needed only on the closed length interval
and only eventually. -/
theorem lower_of_scale {J : ℕ → ℝ → ℝ} {v : ℕ → Coeff} {base : ℕ → ℝ}
    (hscale : Tendsto (fun m => scale m (v m)) atTop (𝓝 0))
    (hpos : ∀ᶠ m in atTop, 2 < (v m).1)
    (hbase : Tendsto base atTop (𝓝 1))
    (hJ : ∀ᶠ m in atTop, ∀ x ∈ Icc (0 : ℝ) 1, J m x = base m * F m (v m) x) :
    ∃ s, Lower J s := by
  classical
  obtain ⟨M, hM⟩ := (eventually_peak hscale hpos).exists_forall_of_atTop
  let s := fun m => if hm : M ≤ m then (hM m hm).exists.choose else 0
  have hp : ∀ᶠ m in atTop, Peak (F m (v m)) (s m) := by
    filter_upwards [eventually_ge_atTop M] with m hm
    simp only [s, dite_eq_left hm]
    exact (hM m hm).exists.choose_spec
  have hs := tendsto_peak hscale hp
  have hval : Tendsto (fun m => J m (s m)) atTop (𝓝 1) := by
    have ht := hbase.mul (tendsto_F hscale hs)
    simp only [mul_zero, Real.exp_zero, sub_zero, one_pow, one_mul] at ht
    apply ht.congr'
    filter_upwards [hJ, hp] with m hm hpm
    exact (hm _ (Ioo_subset_Icc_self hpm.1)).symm
  have hend : Tendsto (fun m : ℕ => (m + 2 : ℝ) * J m 1) atTop (𝓝 (Real.exp 2)) := by
    have ht := hbase.mul (tendsto_endpoint hscale)
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [hJ] with m hm
    rw [hm 1 (right_mem_Icc.mpr zero_le_one)]
    ring
  refine ⟨s, ?_, hs, hval, hend, ratio_equivalent hval hend⟩
  filter_upwards [hp, hbase.eventually_const_lt zero_lt_one, hJ] with m hpm hbm hm
  exact hpm.mul_congr hbm hm

/-- Bounded coefficients and a positive initial derivative suffice. -/
theorem lower_of_bounded {J : ℕ → ℝ → ℝ} {v : ℕ → Coeff} {base : ℕ → ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ v))
    (hpos : ∀ᶠ m in atTop, 0 < deriv (F m (v m)) 0)
    (hbase : Tendsto base atTop (𝓝 1))
    (hJ : ∀ᶠ m in atTop, ∀ x ∈ Icc (0 : ℝ) 1, J m x = base m * F m (v m) x) :
    ∃ s, Lower J s := by
  refine lower_of_scale (tendsto_scale hb) ?_ hbase hJ
  filter_upwards [eventually_ge_atTop 2, hpos] with m hm hp
  rw [(hasDerivAt_F_zero hm (v m)).deriv] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (q_pos m).le)


/-! ## The exact factorization in Section 7 -/

def detPoly (v : Coeff) (u : ℝ) : ℝ := 1 + v.1 * u + v.2.1 * u ^ 2

def adjPoly (v : Coeff) (u : ℝ) : ℝ := v.2.2.1 + v.2.2.2 * u

/-- The determinant and the adjugate form of the *whole product*, evaluated
using the two planar functions. There are no inverses or nonsingularity conditions. -/
def factorized (m : ℕ) (det adj : ℝ → ℝ) (s : ℝ) : ℝ :=
  let u := q m * s
  (1 - s) ^ 2 * ((1 + 2 * u) ^ m * det u) +
    s ^ 2 * (3 - 2 * s) * (q m ^ 2 *
      ((m : ℝ) * (1 + 2 * u) ^ (m - 1) * det u + (1 + 2 * u) ^ m * adj u))

theorem F_eq_factorized {m : ℕ} (hm : 1 ≤ m) (v : Coeff) (s : ℝ) :
    F m v s = factorized m (detPoly v) (adjPoly v) s := by
  have hL : L (scale m v) s = 1 + 2 * (q m * s) := by unfold L scale; ring
  have hD : D (scale m v) s = detPoly v (q m * s) := by unfold D scale detPoly; ring
  have hR : R (scale m v) s = (1 - q m) * detPoly v (q m * s) +
      L (scale m v) s * q m * adjPoly v (q m * s) := by
    rw [R, hD]
    simp only [scale, adjPoly]
    ring
  have hw : 1 - q m = (m : ℝ) * q m := by linarith [q_mul m]
  unfold F P factorized
  dsimp only
  rw [hD, hR, hL, hw, show (1 + 2 * (q m * s)) ^ m =
    (1 + 2 * (q m * s)) ^ (m - 1) * (1 + 2 * (q m * s)) by
      rw [← pow_succ, Nat.sub_add_cancel hm]]
  change _ * (_ + _ * q m * _) = _
  ring

open Matrix

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec₂ := Fin 2 → ℝ

/-- `(tr G, det G, |z|², zᵀ adj G z)`. -/
def ofMatrix (G : Mat₂) (z : Vec₂) : Coeff :=
  (G.trace, G.det, z ⬝ᵥ z, z ⬝ᵥ G.adjugate *ᵥ z)

theorem det_two (G : Mat₂) (z : Vec₂) (u : ℝ) :
    (1 + u • G).det = detPoly (ofMatrix G z) u := by
  simp [detPoly, ofMatrix, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

theorem adj_two (G : Mat₂) (z : Vec₂) (u : ℝ) :
    z ⬝ᵥ (1 + u • G).adjugate *ᵥ z = adjPoly (ofMatrix G z) u := by
  simp [adjPoly, ofMatrix, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem F_eq_matrix {m : ℕ} (hm : 1 ≤ m) (G : Mat₂) (z : Vec₂) (s : ℝ) :
    F m (ofMatrix G z) s = factorized m (fun u => (1 + u • G).det)
      (fun u => z ⬝ᵥ (1 + u • G).adjugate *ᵥ z) s := by
  rw [F_eq_factorized hm, ← funext (det_two G z), ← funext (adj_two G z)]


/-! ## Recovering all the coefficients from the planar deformation -/

/-- Normalized length profile from the determinant lemma in dimension two. -/
def planar (v : Coeff) (s : ℝ) : ℝ :=
  (1 - s) ^ 2 * detPoly v s + s ^ 2 * (3 - 2*s) * adjPoly v s

theorem planar_hasDerivAt_zero (v : Coeff) :
    HasDerivAt (planar v) (v.1 - 2) 0 := by
  have hx := hasDerivAt_id' (0 : ℝ)
  have hd := ((hx.const_mul v.1).const_add 1).add ((hx.pow 2).const_mul v.2.1)
  have ha := (hx.const_mul v.2.2.2).const_add v.2.2.1
  have hf := (((hx.const_sub 1).pow 2).mul hd).add
    (((hx.pow 2).mul ((hx.const_mul 2).const_sub 3)).mul ha)
  convert hf using 1
  · rfl
  simp
  ring

/-- Four positive finite lengths determine the four coefficients. No endpoint
information, derivatives, or analytic continuation are necessary. -/
theorem planar_injective {v w : Coeff}
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, planar v s = planar w s) : v = w := by
  have h₂ := h (1/2) (by constructor <;> norm_num)
  have h₃ := h (1/3) (by constructor <;> norm_num)
  have h₄ := h (1/4) (by constructor <;> norm_num)
  have h₅ := h (1/5) (by constructor <;> norm_num)
  unfold planar detPoly adjPoly at h₂ h₃ h₄ h₅
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> linarith only [h₂, h₃, h₄, h₅]

def loss (ε : ℝ) : ℝ := 2 * ε ^ 2 / (1 + 2*ε) ^ 3

def baseValue (ε : ℝ) : ℝ := 1 - loss ε

def areaRate (ε : ℝ) : ℝ := (1 + ε) / (1 + 2*ε)

def lengthFraction (ε b : ℝ) : ℝ := areaRate ε * b / (1 + areaRate ε * b)

/-- Value of the three-generator planar factor when the horizontal generator
has length parameter `1+b`. -/
def planarValue (ε b : ℝ) : ℝ :=
  1 - 2 * (1+b)^2 * ε^2 / ((1+b)*(1+ε)+ε)^3

def delta (ε : ℝ) : ℝ :=
  2 * ε^2 * (1 - ε) / ((1 + 2*ε)^3 * (1 + ε) * baseValue ε)

theorem baseValue_pos {ε : ℝ} (he : 0 ≤ ε) : 0 < baseValue ε := by
  have hd : 0 < (1 + 2*ε)^3 := by positivity
  rw [baseValue, loss, sub_pos, div_lt_iff₀ hd]
  nlinarith [sq_nonneg ε, pow_nonneg he 3]

theorem delta_pos {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : 0 < delta ε := by
  have := baseValue_pos he.le
  have := sub_pos.mpr he'
  unfold delta
  positivity

theorem planarValue_zero (ε : ℝ) : planarValue ε 0 = baseValue ε := by
  simp [planarValue, baseValue, loss, show 1 + ε + ε = 1 + 2*ε by ring]

/-- `k` is the relative deficit, and `r` accounts for the length change. -/
def k (ε : ℝ) : ℝ := loss ε / baseValue ε
def r (ε : ℝ) : ℝ := ε / (1 + ε)

theorem delta_eq {ε : ℝ} (he : 0 ≤ ε) : delta ε = k ε * (1 - 2 * r ε) := by
  have := baseValue_pos he
  unfold delta k r loss
  field_simp
  ring

/-- The planar coefficients, extracted entirely from the value identity. -/
def epsilonCoeff (ε : ℝ) : Coeff :=
  let d := k ε * (1 + r ε)^2
  (2 + delta ε, 2*d, 1 + k ε - d, d)

theorem planar_epsilonCoeff {ε : ℝ} (he : 0 ≤ ε) (s : ℝ) :
    planar (epsilonCoeff ε) s = 1 + k ε * (1 - (1 + r ε * s)^2 * (1 - s)) := by
  simp only [planar, epsilonCoeff, detPoly, adjPoly, delta_eq he]
  ring

theorem planar_epsilon_deriv (ε : ℝ) :
    HasDerivAt (planar (epsilonCoeff ε)) (delta ε) 0 := by
  simpa [epsilonCoeff] using planar_hasDerivAt_zero (epsilonCoeff ε)

theorem product_epsilon_deriv {m : ℕ} (hm : 2 ≤ m) (ε : ℝ) :
    HasDerivAt (F m (epsilonCoeff ε)) (delta ε / (m + 1 : ℝ)) 0 := by
  convert hasDerivAt_F_zero hm (epsilonCoeff ε) using 1
  simp only [epsilonCoeff, q]
  ring


theorem lengthFraction_eq {ε b : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ b) :
    lengthFraction ε b = (1+ε)*b / ((1+b)*(1+ε)+ε) := by
  unfold lengthFraction areaRate
  field_simp
  ring

theorem planarValue_eq {ε b : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ b) :
    planarValue ε b = baseValue ε * planar (epsilonCoeff ε) (lengthFraction ε b) := by
  have hk : baseValue ε * k ε = loss ε := mul_div_cancel₀ _ (baseValue_pos he).ne'
  have h1 : 1 + r ε * lengthFraction ε b =
      (1+2*ε)*(1+b) / ((1+b)*(1+ε)+ε) := by
    rw [lengthFraction_eq he hb, r]
    field_simp
    ring
  have h2 : 1 - lengthFraction ε b = (1+2*ε) / ((1+b)*(1+ε)+ε) := by
    rw [lengthFraction_eq he hb]
    field_simp
    ring
  rw [planar_epsilonCoeff he, h1, h2, mul_add, mul_one, ← mul_assoc, hk, baseValue,
    planarValue, loss]
  field_simp
  ring

theorem lengthFraction_surj {ε s : ℝ} (he : 0 ≤ ε) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ b : ℝ, 0 < b ∧ lengthFraction ε b = s := by
  have ha : 0 < areaRate ε := by unfold areaRate; positivity
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  refine ⟨s / (areaRate ε * (1-s)), by positivity, ?_⟩
  unfold lengthFraction
  field_simp
  ring

/-- One may identify the coefficients using only the positive-length planar law. -/
theorem coeff_of_planarValue {ε : ℝ} (he : 0 ≤ ε) {v : Coeff}
    (hv : ∀ b : ℝ, 0 < b → baseValue ε * planar v (lengthFraction ε b) = planarValue ε b) :
    v = epsilonCoeff ε := by
  apply planar_injective
  intro s hs
  obtain ⟨b, hb, rfl⟩ := lengthFraction_surj he hs
  exact mul_left_cancel₀ (baseValue_pos he).ne' ((hv b hb).trans (planarValue_eq he hb.le))

theorem tendsto_baseValue {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => baseValue (ε m)) atTop (𝓝 1) := by
  have hc : ContinuousAt baseValue 0 := by
    unfold baseValue loss
    fun_prop (disch := norm_num)
  simpa [Function.comp_def, baseValue, loss] using hc.tendsto.comp he

theorem tendsto_epsilonCoeff {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => epsilonCoeff (ε m)) atTop (𝓝 (2, 0, 1, 0)) := by
  have hc : ContinuousAt epsilonCoeff 0 := by
    unfold epsilonCoeff delta k r baseValue loss
    fun_prop (disch := norm_num)
  simpa [Function.comp_def, epsilonCoeff, delta, k, r, baseValue, loss] using hc.tendsto.comp he

/-- The profile for the explicit one-plane, m-interval family. -/
def invariant (m : ℕ) (ε s : ℝ) : ℝ := baseValue ε * F m (epsilonCoeff ε) s

theorem lower_epsilon {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ m in atTop, 0 < ε m)
    {J : ℕ → ℝ → ℝ}
    (hJ : ∀ᶠ m in atTop, ∀ x ∈ Icc (0 : ℝ) 1, J m x = invariant m (ε m) x) :
    ∃ s, Lower J s := by
  refine lower_of_scale (tendsto_scale (tendsto_epsilonCoeff he).norm.isBoundedUnder_le)
    ?_ (tendsto_baseValue he) hJ
  filter_upwards [hp, he.eventually_lt_const zero_lt_one] with m hm hm'
  exact lt_add_of_pos_right 2 (delta_pos hm hm')

/-- In particular the explicit family requires no asymptotic hypotheses on the matrices. -/
theorem lower_invariant {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ m in atTop, 0 < ε m) :
    ∃ s, Lower (fun m => invariant m (ε m)) s :=
  lower_epsilon he hp (Eventually.of_forall fun _ _ _ => rfl)


/-- The geometric interface consists of the planar value law and the product law.
No bounds, regularity, or positivity of the coefficient data are required. -/
theorem lower_of_planar {ε : ℕ → ℝ} {v : ℕ → Coeff} {J : ℕ → ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ m in atTop, 0 < ε m)
    (hplane : ∀ᶠ m in atTop, ∀ b : ℝ, 0 < b →
      baseValue (ε m) * planar (v m) (lengthFraction (ε m) b) = planarValue (ε m) b)
    (hprod : ∀ᶠ m in atTop, ∀ x ∈ Icc (0 : ℝ) 1, J m x =
      baseValue (ε m) * factorized m (detPoly (v m)) (adjPoly (v m)) x) :
    ∃ s, Lower J s := by
  apply lower_epsilon he hp
  filter_upwards [eventually_ge_atTop 1, hp, hplane, hprod] with m hm hm' hv hj x hx
  rw [hj _ hx, ← F_eq_factorized hm, coeff_of_planarValue hm'.le hv]
  rfl

/-- The same conclusion using explicit 2×2 matrices in the product formula. -/
theorem lower_of_matrix {ε : ℕ → ℝ} {G : ℕ → Mat₂} {z : ℕ → Vec₂} {J : ℕ → ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ m in atTop, 0 < ε m)
    (hplane : ∀ᶠ m in atTop, ∀ b : ℝ, 0 < b →
      baseValue (ε m) * planar (ofMatrix (G m) (z m)) (lengthFraction (ε m) b) =
        planarValue (ε m) b)
    (hprod : ∀ᶠ m in atTop, ∀ x ∈ Icc (0 : ℝ) 1, J m x =
      baseValue (ε m) * factorized m (fun u => (1 + u • G m).det)
        (fun u => z m ⬝ᵥ (1 + u • G m).adjugate *ᵥ z m) x) :
    ∃ s, Lower J s := by
  apply lower_epsilon he hp
  filter_upwards [eventually_ge_atTop 1, hp, hplane, hprod] with m hm hm' hv hj x hx
  rw [hj _ hx, ← F_eq_matrix hm, coeff_of_planarValue hm'.le hv]
  rfl

/-- A particular admissible choice, ε = 1/(m+1). -/
theorem lower_explicit : ∃ s, Lower (fun m => invariant m (q m)) s :=
  lower_invariant tendsto_q (Eventually.of_forall q_pos)


/-! ## Returning to the original length and indexing by quotient dimension -/

/-- Compactify any positive volume growth rate. -/
def fraction (A b : ℝ) : ℝ := A * b / (1 + A * b)

theorem fraction_mem {A b : ℝ} (ha : 0 < A) (hb : 0 ≤ b) :
    fraction A b ∈ Ico (0 : ℝ) 1 := by
  unfold fraction
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem fraction_inverse {A s : ℝ} (ha : 0 < A) (hs : s ∈ Ioo (0 : ℝ) 1) :
    fraction A (s / (A * (1-s))) = s := by
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  unfold fraction
  field_simp
  ring

theorem fraction_injective {A b t : ℝ} (ha : 0 < A) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : fraction A b = fraction A t) : b = t := by
  unfold fraction at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  apply mul_left_cancel₀ ha.ne'
  linarith

/-- Strict global maximality and stationarity in the original unbounded length.
The value function need only agree with the profile on nonnegative lengths. -/
theorem Peak.pullback {f g : ℝ → ℝ} {s A : ℝ} (hs : Peak f s) (ha : 0 < A)
    (hg : ∀ t : ℝ, 0 ≤ t → g t = f (fraction A t)) :
    ∃ b : ℝ, 0 < b ∧ HasDerivAt g 0 b ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ b → g t < g b) ∧ f 1 < g b ∧ g b = f s := by
  let b := s / (A * (1-s))
  have hb : 0 < b := div_pos hs.1.1 (mul_pos ha (sub_pos.mpr hs.1.2))
  have hbs : fraction A b = s := fraction_inverse ha hs.1
  have hgb := (hg b hb.le).trans (congrArg f hbs)
  refine ⟨b, hb, ?_, ?_, ?_, hgb⟩
  · have hd : DifferentiableAt ℝ (fraction A) b := by
      unfold fraction
      fun_prop (disch := positivity)
    have hcomp := hs.2.1.comp_of_eq b hd.hasDerivAt hbs.symm
    rw [zero_mul] at hcomp
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hb] with t ht
    exact hg t ht.le
  · intro t ht hne
    rw [hgb, hg t ht]
    apply hs.2.2 _ (Ico_subset_Icc_self (fraction_mem ha ht))
    exact fun h => hne (fraction_injective ha ht hb.le (h.trans hbs.symm))
  · rw [hgb]
    exact hs.2.2 1 (right_mem_Icc.mpr zero_le_one) hs.1.2.ne'

/-- The normalization in the statement of the loss theorem. -/
theorem Lower.ratio_limit {J : ℕ → ℝ → ℝ} {s : ℕ → ℝ} (hl : Lower J s) :
    Tendsto (fun m => J m (s m) / J m 1 / ((m + 2 : ℝ) / Real.exp 2)) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun m : ℕ => show (m + 2 : ℝ) / Real.exp 2 ≠ 0 by positivity)).mp
      hl.ratio

/-- Pass from the number of intervals to the quotient dimension `h=m+1`.
The predicate `S h I R` may request a *single* witness in dimension `h+1`
realizing the invariant `I` and ratio `R` together. -/
theorem Lower.realize {J : ℕ → ℝ → ℝ} {s : ℕ → ℝ} (hl : Lower J s)
    {S : ℕ → ℝ → ℝ → Prop}
    (hS : ∀ᶠ m in atTop, ∀ x, Peak (J m) x → S (m+1) (J m x) (J m x / J m 1)) :
    ∃ I R : ℕ → ℝ, Tendsto I atTop (𝓝 1) ∧
      Tendsto (fun h : ℕ => R h / ((h+1) / Real.exp 2)) atTop (𝓝 1) ∧
      ∀ᶠ h in atTop, S h (I h) (R h) := by
  let I := fun h : ℕ => J (h-1) (s (h-1))
  let R := fun h : ℕ => I h / J (h-1) 1
  refine ⟨I, R, hl.values.comp (tendsto_sub_atTop_nat 1), ?_, ?_⟩
  · apply (hl.ratio_limit.comp (tendsto_sub_atTop_nat 1)).congr'
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hcast : ((h-1 : ℕ) : ℝ) + 2 = (h : ℝ) + 1 := by
      rw [Nat.cast_sub hh, Nat.cast_one]
      ring
    simp only [Function.comp_apply, R, I, hcast]
  · filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually hS,
      (tendsto_sub_atTop_nat 1).eventually hl.peaks] with h hh hS' hp
    have hx := hS' _ hp
    rw [Nat.sub_add_cancel hh] at hx
    exact hx


/-! ## From block matrices to the factorization

Expanding cofactors by replacement of one row lets us use the triangular
block determinant identity even at a singular block.
-/

section Blocks

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing 𝕜]

theorem det_update_inl (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) (j : ι) (y : ι ⊕ κ → 𝕜) :
    ((fromBlocks A 0 0 B).updateRow (.inl j) y).det =
      (A.updateRow j (y ∘ Sum.inl)).det * B.det := by
  rw [show (fromBlocks A 0 0 B).updateRow (.inl j) y =
    fromBlocks (A.updateRow j (y ∘ Sum.inl))
      ((0 : Matrix ι κ 𝕜).updateRow j (y ∘ Sum.inr)) 0 B by
        ext (i | i) (k | k) <;> simp [Matrix.updateRow_apply]]
  exact det_fromBlocks_zero₂₁ ..

theorem det_update_inr (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) (j : κ) (y : ι ⊕ κ → 𝕜) :
    ((fromBlocks A 0 0 B).updateRow (.inr j) y).det =
      A.det * (B.updateRow j (y ∘ Sum.inr)).det := by
  rw [show (fromBlocks A 0 0 B).updateRow (.inr j) y =
    fromBlocks A 0 ((0 : Matrix κ ι 𝕜).updateRow j (y ∘ Sum.inl))
      (B.updateRow j (y ∘ Sum.inr)) by
        ext (i | i) (k | k) <;> simp [Matrix.updateRow_apply]]
  exact det_fromBlocks_zero₁₂ ..

/-- Division-free adjugate formula for a block diagonal matrix. -/
theorem adjugate_blocks (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) :
    (fromBlocks A 0 0 B).adjugate =
      fromBlocks (B.det • A.adjugate) 0 0 (A.det • B.adjugate) := by
  ext (i | i) (j | j)
  · have h : (Pi.single (Sum.inl i : ι ⊕ κ) (1 : 𝕜)) ∘ Sum.inl = Pi.single i 1 := by
      funext k; simp [Pi.single_apply]
    rw [adjugate_apply, det_update_inl, h, fromBlocks_apply₁₁, Matrix.smul_apply,
      smul_eq_mul, adjugate_apply, mul_comm]
  · rw [adjugate_apply, det_update_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
    apply mul_eq_zero_of_right
    apply det_eq_zero_of_row_eq_zero j
    simp
  · rw [adjugate_apply, det_update_inl, fromBlocks_apply₂₁, Matrix.zero_apply]
    apply mul_eq_zero_of_left
    apply det_eq_zero_of_row_eq_zero j
    simp
  · have h : (Pi.single (Sum.inr i : ι ⊕ κ) (1 : 𝕜)) ∘ Sum.inr = Pi.single i 1 := by
      funext k; simp [Pi.single_apply]
    rw [adjugate_apply, det_update_inr, h, fromBlocks_apply₂₂, Matrix.smul_apply,
      smul_eq_mul, adjugate_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem quadratic_blocks (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) (x : ι → 𝕜) (y : κ → 𝕜) :
    (Sum.elim x y) ⬝ᵥ (fromBlocks A 0 0 B) *ᵥ (Sum.elim x y) =
      x ⬝ᵥ A *ᵥ x + y ⬝ᵥ B *ᵥ y := by
  rw [fromBlocks_mulVec]
  simp [Function.comp_def]

end Blocks

def blockG (m : ℕ) (G : Mat₂) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  q m • fromBlocks G 0 0 ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))

def blockZ (m : ℕ) (z : Vec₂) : Fin 2 ⊕ Fin m → ℝ :=
  q m • (Sum.elim z (fun _ => 1))

theorem block_pencil (m : ℕ) (G : Mat₂) (s : ℝ) :
    1 + s • blockG m G = fromBlocks (1 + (q m * s) • G) 0 0
      ((1 + 2 * (q m * s)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  unfold blockG
  rw [← fromBlocks_one, smul_smul, fromBlocks_smul, fromBlocks_add, smul_zero, smul_zero,
    zero_add, zero_add, mul_comm s, smul_smul, mul_comm _ (2 : ℝ), add_smul, one_smul]

theorem det_block_pencil (m : ℕ) (G : Mat₂) (s : ℝ) :
    (1 + s • blockG m G).det =
      (1 + 2 * (q m * s)) ^ m * (1 + (q m * s) • G).det := by
  rw [block_pencil, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, Fintype.card_fin,
    mul_comm]

theorem adj_block_pencil (m : ℕ) (G : Mat₂) (z : Vec₂) (s : ℝ) :
    blockZ m z ⬝ᵥ (1 + s • blockG m G).adjugate *ᵥ blockZ m z =
      q m ^ 2 * ((m : ℝ) * (1 + 2 * (q m * s)) ^ (m - 1) * (1 + (q m * s) • G).det
        + (1 + 2 * (q m * s)) ^ m * (z ⬝ᵥ (1 + (q m * s) • G).adjugate *ᵥ z)) := by
  rw [block_pencil, adjugate_blocks, det_smul, det_one, mul_one, adjugate_smul,
    adjugate_one, Fintype.card_fin]
  unfold blockZ
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, quadratic_blocks, smul_mulVec,
    dotProduct_smul, smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul,
    one_mulVec]
  have h : ((fun _ : Fin m => (1 : ℝ)) ⬝ᵥ (fun _ => 1)) = (m : ℝ) := by simp [dotProduct]
  rw [h]
  simp only [smul_eq_mul]
  ring

/-- The determinant and adjugate expression in equation (poly). -/
def profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (z : ι → ℝ) (s : ℝ) : ℝ :=
  (1-s)^2 * (1 + s • G).det + s^2 * (3-2*s) * (z ⬝ᵥ (1 + s • G).adjugate *ᵥ z)

theorem profile_two (G : Mat₂) (z : Vec₂) (s : ℝ) :
    profile G z s = planar (ofMatrix G z) s := by
  rw [profile, det_two G z, adj_two]
  rfl

theorem profile_blocks {m : ℕ} (hm : 1 ≤ m) (G : Mat₂) (z : Vec₂) (s : ℝ) :
    profile (blockG m G) (blockZ m z) s = F m (ofMatrix G z) s := by
  rw [profile, det_block_pencil, adj_block_pencil, F_eq_matrix hm]
  rfl


/-- The only hypothesis on the planar block is its value identity at finite lengths. -/
theorem invariant_of_blocks {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (he : 0 ≤ ε)
    {G : Mat₂} {z : Vec₂}
    (hv : ∀ b : ℝ, 0 < b →
      baseValue ε * profile G z (lengthFraction ε b) = planarValue ε b) (s : ℝ) :
    baseValue ε * profile (blockG m G) (blockZ m z) s = invariant m ε s := by
  simp only [profile_two] at hv
  rw [profile_blocks hm, coeff_of_planarValue he hv]
  rfl

/-- A block-matrix version of the construction. The planar data need exist only
for each sufficiently large dimension individually. -/
theorem lower_of_blocks {ε : ℕ → ℝ} {J : ℕ → ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ m in atTop, 0 < ε m)
    (hb : ∀ᶠ m in atTop, ∃ (G : Mat₂) (z : Vec₂),
      (∀ b : ℝ, 0 < b → baseValue (ε m) * profile G z (lengthFraction (ε m) b) =
        planarValue (ε m) b) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, J m s = baseValue (ε m) * profile (blockG m G) (blockZ m z) s) :
    ∃ s, Lower J s := by
  apply lower_epsilon he hp
  filter_upwards [eventually_ge_atTop 1, hp, hb] with m hm hm' h s hs
  obtain ⟨G, z, hv, hj⟩ := h
  exact (hj s hs).trans (invariant_of_blocks hm hm'.le hv s)


theorem tendsto_fraction {A : ℝ} (ha : 0 < A) : Tendsto (fraction A) atTop (𝓝 1) := by
  have ht : Tendsto (fun b : ℝ => 1 + A*b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop ha)
  have hu := (tendsto_inv_atTop_zero.comp ht).const_sub 1
  rw [sub_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  simp only [fraction, Function.comp_apply]
  field_simp
  ring

/-- If the quotient is known as the infinite-length limit, the product formula
need only be supplied for finite lengths. -/
theorem invariant_quotient {m : ℕ} {ε A B : ℝ} {g : ℝ → ℝ}
    (ha : 0 < A) (hg : ∀ b : ℝ, 0 ≤ b → g b = invariant m ε (fraction A b))
    (hb : Tendsto g atTop (𝓝 B)) : B = invariant m ε 1 := by
  have hc : Continuous (invariant m ε) := continuous_const.mul (continuous_F m _)
  apply tendsto_nhds_unique hb
  apply (hc.continuousAt.tendsto.comp (tendsto_fraction ha)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b h
  exact (hg b h).symm

/-- A version in the exact sequence and dimension conventions of `ProductExamples`.
The predicate `S` carries the geometric witness. The inputs are a finite-length law,
the limiting quotient, and the geometric implication for a strict global maximum.
The proof chooses ε = 1/(m+1). -/
theorem product_examples {S : ℕ → ℝ → ℝ → Prop}
    (hgeom : ∀ᶠ m : ℕ in atTop, 0 < q m → q m ≤ 1/4 →
      ∃ (A B : ℝ) (g : ℝ → ℝ), 0 < A ∧
        (∀ t : ℝ, 0 ≤ t → g t = invariant m (q m) (fraction A t)) ∧
        Tendsto g atTop (𝓝 B) ∧
        ∀ b : ℝ, 0 < b → HasDerivAt g 0 b →
          (∀ t : ℝ, 0 ≤ t → t ≠ b → g t < g b) → B < g b →
            S (m+1) (g b) (g b / B)) :
    ∃ I R : ℕ → ℝ, Tendsto I atTop (𝓝 1) ∧
      Tendsto (fun h : ℕ => R h / ((h+1) / Real.exp 2)) atTop (𝓝 1) ∧
      ∀ᶠ h in atTop, S h (I h) (R h) := by
  obtain ⟨s, hl⟩ := lower_explicit
  apply hl.realize
  filter_upwards [hgeom, tendsto_q.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)]
    with m hm hq x hx
  obtain ⟨A, B, g, ha, hg, hb, hS⟩ := hm (q_pos m) hq.le
  obtain ⟨b, hb0, hd, hmax, hgt, hv⟩ := hx.pullback ha hg
  have he := invariant_quotient ha hg hb
  rw [← he] at hgt
  rw [← hv, ← he]
  exact hS b hb0 hd hmax hgt

end Stationary.Products

