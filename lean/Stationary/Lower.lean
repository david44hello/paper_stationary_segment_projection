-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Application to stationary chords

The scalar part of Section 3, starting from whitened moment identities.

* `existsUnique_root`, `decimal_lt_s0` and `decimal_bound` handle the constant.
* `application_to_stationary_chords` uses `Moments`, `TraceEstimates`, the
  identity for `tr J` and the weighted corner bound in base dimension `h`.
* `le_liminf_scaled` and `le_liminf_scaled_real` only require the weaker
  `TraceBounds` and take the full dimension `n`.
* `le_liminf_scaled_sInf` transfers a bound uniform over chords to the threshold.

All limits allow an arbitrary index filter, in particular sequences along
`atTop`. The scalar fields `H` and `J` denote traces throughout.
-/

noncomputable section
open Filter Set Real
open scoped Topology

namespace Stationary.Lower

/-! ## The positive root -/

/-- Secant slope of the logarithm with the right endpoint fixed at one. -/
def rate (s : ℝ) : ℝ := -log (1 - s) / s

theorem rate_strictMono : StrictMonoOn rate (Ioo 0 1) := by
  intro s hs t ht hst
  have h := strictConcaveOn_log_Ioi.secant_strict_mono (a := 1) (x := 1 - t) (y := 1 - s)
    zero_lt_one (sub_pos.mpr ht.2) (sub_pos.mpr hs.2)
    (sub_lt_self 1 ht.1).ne (sub_lt_self 1 hs.1).ne (sub_lt_sub_left hst 1)
  simpa only [rate, log_one, sub_zero, sub_right_comm (1 : ℝ) _ 1, sub_self,
    zero_sub, div_neg, neg_div] using h

/-- Degree twelve, with rational arithmetic throughout. -/
theorem exp_decimal : 1 < (1 - (0.7968 : ℝ)) * exp (2 * 0.7968) := by
  have h := sum_le_exp_of_nonneg (x := 2 * 0.7968) (by norm_num) 13
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ 1 - (0.7968 : ℝ)))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exists_root_decimal :
    ∃ s : ℝ, 0.7968 < s ∧ s < 1 ∧ 2 * s = -log (1 - s) := by
  let g (s : ℝ) := (1 - s) * exp (2 * s)
  have hg : Continuous g := by unfold g; fun_prop
  have ha : 1 < g 0.7968 := exp_decimal
  have hb : g 1 < 1 := by simp [g]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (by norm_num : (0.7968 : ℝ) ≤ 1)
    hg.continuousOn (show (1 : ℝ) ∈ Icc (g 1) (g 0.7968) from ⟨hb.le, ha.le⟩)
  have hs' := hs.2.lt_of_ne (fun e ↦ hb.ne (e ▸ he : g 1 = 1))
  refine ⟨s, hs.1.lt_of_ne (fun e ↦ ha.ne' (e.symm ▸ he : g 0.7968 = 1)), hs', ?_⟩
  have hlog := congrArg log he
  unfold g at hlog
  rw [log_mul (sub_pos.mpr hs').ne' (exp_pos _).ne', log_exp, log_one] at hlog
  linarith

def s0 : ℝ := exists_root_decimal.choose

theorem decimal_lt_s0 : 0.7968 < s0 := exists_root_decimal.choose_spec.1
theorem s0_lt_one : s0 < 1 := exists_root_decimal.choose_spec.2.1
theorem s0_eq : 2 * s0 = -log (1 - s0) := exists_root_decimal.choose_spec.2.2
theorem s0_pos : 0 < s0 := lt_trans (by norm_num) decimal_lt_s0

theorem rate_s0 : rate s0 = 2 := (div_eq_iff s0_pos.ne').mpr s0_eq.symm

theorem existsUnique_root :
    ∃! s : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ 2 * s = -log (1 - s) := by
  refine ⟨s0, ⟨⟨s0_pos, s0_lt_one⟩, s0_eq⟩, ?_⟩
  rintro s ⟨hs, he⟩
  apply rate_strictMono.injOn hs ⟨s0_pos, s0_lt_one⟩
  rw [rate_s0]
  exact (div_eq_iff hs.1.ne').mpr he.symm

theorem root_eq_s0 {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1 ∧ 2 * s = -log (1 - s)) : s = s0 :=
  existsUnique_root.unique hs ⟨⟨s0_pos, s0_lt_one⟩, s0_eq⟩

theorem decimal_bound : 2.064 < 2 * s0 / √0.596 := by
  rw [lt_div_iff₀ (by positivity : 0 < √(0.596 : ℝ))]
  have hs : 2.064 * √(0.596 : ℝ) < 2 * 0.7968 := by
    nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.596), sqrt_nonneg (0.596 : ℝ)]
  exact hs.trans (by linarith only [decimal_lt_s0])

/-! ## Scalar data of one whitened chord -/

/-- Nine scalars. In the geometric construction in `Realize.lean`, `H` and `J` are traces,
`m2` is the unweighted second moment of the chord midpoint, and `corner` is the
weighted deficit `h - U(f |Y|²)` for the uniform average `U` on the whitened base. -/
structure Chord where
  D : ℝ
  s : ℝ
  z : ℝ
  w : ℝ
  u : ℝ
  m2 : ℝ
  H : ℝ
  J : ℝ
  corner : ℝ

/-- Vertical moments, stationarity and the elementary inequalities for the base law.
The determinant comparison, trace estimates and weighted bound are kept separate. -/
structure Moments (x : Chord) : Prop where
  s_nonneg : 0 ≤ x.s
  z_pos : 0 < x.z
  z_le : x.z ≤ x.D ^ 2
  w_lower : -x.D * x.z ≤ x.w
  w_upper : x.w ≤ 5 * x.D ^ 3
  u_pos : 0 < x.u
  variance : 1 - x.s = x.u * (1 + 3 * x.z + x.w)
  stationarity : x.H = 3 - 3 * x.u * (1 + x.z) - x.m2
  midpoint : (1 - x.D) * x.m2 ≤ x.s

/-- Transfer from the raw second and third moments `a = U f²`, `b = U f³`.
The lower bound on `b` is just `0 ≤ U(f (f-1)²)`. -/
theorem centered_moment_bounds {D z w a b : ℝ}
    (hD : 0 ≤ D) (ha : a ≤ 2) (hb : b ≤ 6) (hab : 2 * a - 1 ≤ b)
    (hz : z = D ^ 2 * (a - 1)) (hw : w = D ^ 3 * (b - 3 * a + 2)) (hpos : 0 < z) :
    z ≤ D ^ 2 ∧ -D * z ≤ w ∧ w ≤ 5 * D ^ 3 := by
  have ha' : 1 ≤ a := by
    by_contra! h
    exact hpos.not_ge (hz.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg _) (sub_nonpos.mpr h.le)))
  subst z w
  constructor
  · exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hab (pow_nonneg hD 3)]
  · rw [mul_comm 5]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hD _)

namespace Chord

def q (x : Chord) : ℝ := 3 * x.z + x.w
def A (x : Chord) : ℝ := 3 * (x.q - x.z) / (1 + x.q)
def coeff (x : Chord) : ℝ := 3 - 1 / (1 - x.D) - x.A
def margin (x : Chord) : ℝ := (2 - x.A) * (3 - x.D) - 3

end Chord

namespace Moments

variable {x : Chord} (h : Moments x)
include h

theorem D_pos : 0 < x.D := by
  by_contra! hd
  have h' : 0 ≤ -x.D * x.z := mul_nonneg (neg_nonneg.mpr hd) h.z_pos.le
  have h'' : x.D ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd
  have he : x.D = 0 := by
    by_contra hn
    exact (mul_pos (neg_pos.mpr (hd.lt_of_ne hn)) h.z_pos).not_ge
      (h.w_lower.trans (h.w_upper.trans (by linarith)))
  have hz := h.z_pos.trans_le h.z_le
  simp [he] at hz

theorem q_lower : (3 - x.D) * x.z ≤ x.q := by
  unfold Chord.q
  linarith only [h.w_lower]

theorem q_upper : x.q ≤ 3 * x.D ^ 2 + 5 * x.D ^ 3 := by
  unfold Chord.q
  linarith only [h.z_le, h.w_upper]

theorem z_le_q (hd : x.D < 1) : x.z ≤ x.q :=
  (le_mul_of_one_le_left h.z_pos.le (by linarith : 1 ≤ 3 - x.D)).trans h.q_lower

theorem denom_pos (hd : x.D < 1) : 0 < 1 + x.q :=
  add_pos one_pos (h.z_pos.trans_le (h.z_le_q hd))

theorem s_lt_one (hd : x.D < 1) : x.s < 1 := by
  apply sub_pos.mp
  rw [h.variance, add_assoc]
  exact mul_pos h.u_pos (h.denom_pos hd)

theorem A_nonneg (hd : x.D < 1) : 0 ≤ x.A :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (h.z_le_q hd))) (h.denom_pos hd).le

theorem trace_identity (hd : x.D < 1) :
    x.H = 3 * x.s - x.m2 + x.A * (1 - x.s) := by
  have hv : 1 - x.s = x.u * (1 + x.q) := by rw [h.variance, add_assoc]; rfl
  have he : x.A * (1 - x.s) = 3 * (x.q - x.z) * x.u := by
    rw [hv, mul_left_comm, Chord.A, div_mul_cancel₀ _ (h.denom_pos hd).ne', mul_comm]
  rw [he, h.stationarity]
  unfold Chord.q at hv ⊢
  linarith only [hv]

theorem m2_le (hd : x.D < 1) : x.m2 ≤ 1 / (1 - x.D) * x.s := by
  rw [one_div, le_inv_mul_iff₀ (sub_pos.mpr hd)]
  exact h.midpoint

theorem trace_lower (hd : x.D < 1) : x.A + x.coeff * x.s ≤ x.H := by
  rw [h.trace_identity hd, Chord.coeff]
  linarith only [h.m2_le hd]

/-- An explicit error in `2s ≤ tr H + O(D)`. -/
theorem twice_s_le (hd : x.D ≤ 1 / 2) : 2 * x.s ≤ x.H + 2 * x.D := by
  have hd' : x.D < 1 := by linarith
  have hdiv : 1 / (1 - x.D) ≤ 1 + 2 * x.D := by
    rw [div_le_iff₀ (sub_pos.mpr hd')]
    nlinarith only [mul_le_mul_of_nonneg_left hd h.D_pos.le]
  have ha := mul_nonneg (h.A_nonneg hd') (sub_pos.mpr (h.s_lt_one hd')).le
  rw [h.trace_identity hd']
  linarith only [ha, h.m2_le hd', mul_le_mul_of_nonneg_right hdiv h.s_nonneg,
    mul_le_of_le_one_right h.D_pos.le (h.s_lt_one hd').le]

/-- The uniform estimate for the constant term, with a coefficient tending to three.
The identity `A (1 + q) = 3 (q - z)` avoids any division by a possibly tiny `z`. -/
theorem log_gap (hd : x.D < 1) (ha : x.A ≤ 2) :
    x.margin * x.z ≤ x.A - log (1 + x.q) := by
  have he : x.A * (1 + x.q) = 3 * (x.q - x.z) :=
    div_mul_cancel₀ _ (h.denom_pos hd).ne'
  unfold Chord.margin
  linarith only [he, log_le_sub_one_of_pos (h.denom_pos hd),
    mul_le_mul_of_nonneg_left h.q_lower (sub_nonneg.mpr ha)]

theorem log_trace_lower (hd : x.D < 1) (ha : x.A ≤ 2) :
    x.margin * x.z + (x.coeff * x.s + log (1 - x.s)) ≤ x.H + log x.u := by
  have hv : 1 - x.s = x.u * (1 + x.q) := by rw [h.variance, add_assoc]; rfl
  rw [hv, log_mul h.u_pos.ne' (h.denom_pos hd).ne']
  linarith only [h.log_gap hd ha, h.trace_lower hd]

/-- For any fixed cutoff below the positive root, the logarithmic inequality
rules out the entire interval from zero to that cutoff, including zero. -/
theorem cutoff_lt_s (hd : x.D < 1) (ha : x.A ≤ 2)
    (hu : x.H + log x.u < x.margin * x.z)
    {t : ℝ} (ht : t ∈ Ioo 0 s0) (hk : rate t ≤ x.coeff) : t < x.s := by
  by_contra! hst
  have hn : 0 ≤ x.coeff * x.s + log (1 - x.s) := by
    rcases h.s_nonneg.eq_or_lt with hs | hs
    · simp [← hs]
    have hr : rate x.s ≤ rate t := rate_strictMono.monotoneOn
      ⟨hs, h.s_lt_one hd⟩ ⟨ht.1, ht.2.trans s0_lt_one⟩ hst
    exact neg_le_iff_add_nonneg.mp ((div_le_iff₀ hs).mp (hr.trans hk))
  exact hu.not_ge (le_trans (le_add_of_nonneg_right hn) (h.log_trace_lower hd ha))

end Moments

/-! ## The small-volume regime -/

section Limits

variable {ι : Type*} {l : Filter ι} {x : ι → Chord}

/-- Only a strict gap from three is required of the trace comparison. -/
def LogBound (l : Filter ι) (x : ι → Chord) : Prop :=
  ∃ c : ℝ, c < 3 ∧ ∀ᶠ i in l, (x i).H + log (x i).u ≤ c * (x i).z

variable (hm : ∀ᶠ i in l, Moments (x i))
    (hd : Tendsto (fun i ↦ (x i).D) l (𝓝 0))

include hm hd

theorem tendsto_z : Tendsto (fun i ↦ (x i).z) l (𝓝 0) := by
  have hs : Tendsto (fun i ↦ (x i).D ^ 2) l (𝓝 0) := by simpa using hd.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (hm.mono fun _ h ↦ h.z_pos.le) (hm.mono fun _ h ↦ h.z_le)

theorem tendsto_q : Tendsto (fun i ↦ (x i).q) l (𝓝 0) := by
  have hs : Tendsto (fun i ↦ 3 * (x i).D ^ 2 + 5 * (x i).D ^ 3) l (𝓝 0) := by
    simpa using ((hd.pow 2).const_mul 3).add ((hd.pow 3).const_mul 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_z hm hd) hs ?_
    (hm.mono fun _ h ↦ h.q_upper)
  filter_upwards [hm, hd.eventually (gt_mem_nhds zero_lt_one)] with i h hi
  exact h.z_le_q hi

theorem tendsto_A : Tendsto (fun i ↦ (x i).A) l (𝓝 0) := by
  have hq := tendsto_q hm hd
  simpa only [Chord.A, sub_self, mul_zero, zero_div] using!
    (((hq.sub (tendsto_z hm hd)).const_mul 3).div (hq.const_add 1) (by norm_num))

theorem tendsto_coeff : Tendsto (fun i ↦ (x i).coeff) l (𝓝 2) := by
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).div (hd.const_sub 1) (by norm_num)
  convert (hi.const_sub 3).sub (tendsto_A hm hd) using 2
  · rfl
  · norm_num

theorem tendsto_margin : Tendsto (fun i ↦ (x i).margin) l (𝓝 3) := by
  convert (((tendsto_A hm hd).const_sub 2).mul (hd.const_sub 3)).sub_const 3 using 2
  · rfl
  · norm_num

/-- The lower estimate on the constant term is uniform as `D → 0`. -/
theorem eventually_log_gap {c : ℝ} (hc : c < 3) :
    ∀ᶠ i in l, c * (x i).z < (x i).A - log (1 + (x i).q) := by
  filter_upwards [hm, hd.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_A hm hd).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    (tendsto_margin hm hd).eventually (lt_mem_nhds hc)] with i h hi ha hc'
  exact (mul_lt_mul_of_pos_right hc' h.z_pos).trans_le (h.log_gap hi ha.le)

theorem eventually_lt_s (hu : LogBound l x) {t : ℝ} (ht : t < s0) :
    ∀ᶠ i in l, t < (x i).s := by
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt ht s0_pos)
  have hp : 0 < b := (le_max_right _ _).trans_lt hb
  have hr : rate b < 2 := by
    rw [← rate_s0]
    exact rate_strictMono ⟨hp, hb'.trans s0_lt_one⟩ ⟨s0_pos, s0_lt_one⟩ hb'
  obtain ⟨c, hc, hc'⟩ := hu
  filter_upwards [hm, hd.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_A hm hd).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    (tendsto_margin hm hd).eventually (lt_mem_nhds hc),
    (tendsto_coeff hm hd).eventually (lt_mem_nhds hr), hc'] with i h hi ha hc₁ hk hc₂
  have htr := hc₂.trans_lt (mul_lt_mul_of_pos_right hc₁ h.z_pos)
  exact ((le_max_left _ _).trans_lt hb).trans (h.cutoff_lt_s hi ha.le htr ⟨hp, hb'⟩ hk.le)

theorem s0_le_liminf_s [l.NeBot] (hu : LogBound l x) :
    s0 ≤ liminf (fun i ↦ (x i).s) l := by
  have hupper : ∀ᶠ i in l, (x i).s ≤ 1 := by
    filter_upwards [hm, hd.eventually (gt_mem_nhds zero_lt_one)] with i h hi
    exact (h.s_lt_one hi).le
  exact (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le l hupper)
    ⟨0, hm.mono fun _ h ↦ h.s_nonneg⟩).mpr fun _ ht ↦ eventually_lt_s hm hd hu ht

end Limits

/-! ## From the weighted corner estimate to the volume bound -/

section Volume

variable {ι : Type*} {l : Filter ι} {n : ι → ℝ} {x : ι → Chord}

/-- These are the only consequences needed from the small-`D` matrix estimates. -/
structure TraceBounds (l : Filter ι) (x : ι → Chord) : Prop where
  log_bound : LogBound l x
  transfer : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (x i).H - (x i).J ≤ ε

/-- The weighted inequality in dimension `h = n - 1`, in eventual form. -/
def WeightedBound (l : Filter ι) (n : ι → ℝ) (x : ι → Chord) : Prop :=
  ∀ a : ℝ, √0.596 < a → ∀ᶠ i in l, (x i).corner ≤ a * √(n i - 1)

theorem eventually_lt_J (hm : ∀ᶠ i in l, Moments (x i))
    (hd : Tendsto (fun i ↦ (x i).D) l (𝓝 0)) (ht : TraceBounds l x)
    {b : ℝ} (hb : b < 2 * s0) :
    ∀ᶠ i in l, b < (x i).J := by
  let ε := (2 * s0 - b) / 8
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [hm, hd.eventually (gt_mem_nhds he),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    ht.transfer ε he, eventually_lt_s hm hd ht.log_bound (sub_lt_self s0 he)]
    with i h hi hd' hgap hs
  have htr := h.twice_s_le hd'.le
  unfold ε at *
  linarith only [he, hi, hgap, hs, htr]

theorem eventually_lt_scaled_of_tendsto (hm : ∀ᶠ i in l, Moments (x i))
    (hd : Tendsto (fun i ↦ (x i).D) l (𝓝 0)) (ht : TraceBounds l x)
    (hj : ∀ᶠ i in l, (x i).J = (x i).D * (x i).corner) (hw : WeightedBound l n x)
    {c : ℝ} (hc : c < 2 * s0 / √0.596) :
    ∀ᶠ i in l, c < √(n i) * (x i).D := by
  have hr : 0 < √(0.596 : ℝ) := by positivity
  have hp : 0 < 2 * s0 / √0.596 := div_pos (mul_pos two_pos s0_pos) hr
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hc hp)
  have hb₀ : 0 < b := (le_max_right _ _).trans_lt hb
  let a := 2 * s0 / b
  have ha : √0.596 < a := (lt_div_iff₀ hb₀).mpr (by
    rw [mul_comm]
    exact (lt_div_iff₀ hr).mp hb')
  have ha₀ := hr.trans ha
  have hca : c * a < 2 * s0 := by
    calc
      c * a < b * a := mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt hb) ha₀
      _ = 2 * s0 := mul_div_cancel₀ _ hb₀.ne'
  filter_upwards [hm, hj, hw a ha, eventually_lt_J hm hd ht hca] with i h he hcorner hJ
  apply lt_of_mul_lt_mul_right _ ha₀.le
  calc
    c * a < (x i).J := hJ
    _ = (x i).D * (x i).corner := he
    _ ≤ (x i).D * (a * √(n i - 1)) := mul_le_mul_of_nonneg_left hcorner h.D_pos.le
    _ ≤ (x i).D * (a * √(n i)) := by
      gcongr
      · exact h.D_pos.le
      · linarith
    _ = √(n i) * (x i).D * a := by ring

/-- Restriction to the joint limit along `l` with the volume fraction tending to zero. -/
def smallVolume (l : Filter ι) (x : ι → Chord) : Filter ι :=
  l ⊓ comap (fun i ↦ (x i).D) (𝓝 0)

theorem tendsto_D_smallVolume (l : Filter ι) (x : ι → Chord) :
    Tendsto (fun i ↦ (x i).D) (smallVolume l x) (𝓝 0) :=
  tendsto_iff_comap.mpr inf_le_right

/-- On any sublevel set of the scaled volumes, `D ≤ c / √n → 0`.
This removes the bounded-subsequence restriction, including when there are no such
subsequences. -/
theorem eventually_lt_scaled (hn : Tendsto n l atTop) (hm : ∀ᶠ i in l, Moments (x i))
    (ht : TraceBounds (smallVolume l x) x)
    (hj : ∀ᶠ i in l, (x i).J = (x i).D * (x i).corner) (hw : WeightedBound l n x)
    {c : ℝ} (hc : c < 2 * s0 / √0.596) :
    ∀ᶠ i in l, c < √(n i) * (x i).D := by
  let s := {i | √(n i) * (x i).D ≤ c}
  let f := l ⊓ principal s
  have hf : f ≤ l := inf_le_left
  have hscale : ∀ᶠ i in f, √(n i) * (x i).D ≤ c :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  have hs : Tendsto (fun i ↦ √(n i)) f atTop :=
    Real.tendsto_sqrt_atTop.comp (hn.mono_left hf)
  have hd : Tendsto (fun i ↦ (x i).D) f (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' ((tendsto_const_nhds (x := c)).div_atTop hs)
      ((hm.filter_mono hf).mono fun _ h ↦ h.D_pos.le) ?_
    filter_upwards [hscale, hs.eventually (eventually_gt_atTop 0)] with i hi hi'
    exact (le_div_iff₀ hi').mpr (by rwa [mul_comm])
  have hsmall : f ≤ smallVolume l x := le_inf hf hd.le_comap
  have ht' : TraceBounds f x := by
    obtain ⟨a, ha, ha'⟩ := ht.log_bound
    exact ⟨⟨a, ha, ha'.filter_mono hsmall⟩, fun ε hε ↦ (ht.transfer ε hε).filter_mono hsmall⟩
  have hev := eventually_lt_scaled_of_tendsto (hm.filter_mono hf) hd ht' (hj.filter_mono hf)
    (fun a ha ↦ (hw a ha).filter_mono hf) hc
  exact (eventually_inf_principal.mp hev).mono fun _ h ↦ by_contra fun h' ↦ h' (h (not_lt.mp h'))

/-- Extended-real formulation allows `√n D` to tend to infinity. -/
theorem le_liminf_coe_of_eventually_lt {u : ι → ℝ} {b : ℝ}
    (h : ∀ c : ℝ, c < b → ∀ᶠ i in l, c < u i) :
    (b : EReal) ≤ liminf (fun i ↦ (u i : EReal)) l := by
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real hlt
  exact hc.not_ge (le_liminf_of_le (by isBoundedDefault)
    ((h c (EReal.coe_lt_coe_iff.mp hc')).mono fun _ hi ↦ EReal.coe_le_coe hi.le))

theorem le_liminf_scaled (hn : Tendsto n l atTop) (hm : ∀ᶠ i in l, Moments (x i))
    (ht : TraceBounds (smallVolume l x) x)
    (hj : ∀ᶠ i in l, (x i).J = (x i).D * (x i).corner) (hw : WeightedBound l n x) :
    ((2 * s0 / √0.596 : ℝ) : EReal) ≤ liminf (fun i ↦ (↑(√(n i) * (x i).D) : EReal)) l :=
  le_liminf_coe_of_eventually_lt fun _ hc ↦ eventually_lt_scaled hn hm ht hj hw hc

/-- For the real-valued liminf one needs coboundedness, which follows in particular
from an eventual upper bound on any nontrivial filter. -/
theorem le_liminf_scaled_real (hn : Tendsto n l atTop) (hm : ∀ᶠ i in l, Moments (x i))
    (ht : TraceBounds (smallVolume l x) x)
    (hj : ∀ᶠ i in l, (x i).J = (x i).D * (x i).corner) (hw : WeightedBound l n x)
    (hb : l.IsCoboundedUnder (· ≥ ·) (fun i ↦ √(n i) * (x i).D)) :
    2 * s0 / √0.596 ≤ liminf (fun i ↦ √(n i) * (x i).D) l := by
  have hlow : l.IsBoundedUnder (· ≥ ·) (fun i ↦ √(n i) * (x i).D) :=
    ⟨0, hm.mono fun _ h ↦ mul_nonneg (sqrt_nonneg _) h.D_pos.le⟩
  exact (le_liminf_iff hb hlow).mpr fun _ hc ↦ eventually_lt_scaled hn hm ht hj hw hc

end Volume

/-! ## Inputs in the notation of the paper -/

/-- Scalar use of `I(K)/I(B) ≥ 1`, the trace Taylor estimate, and the bound on
`tr(J²)`. No sign assumption on the determinant is needed beyond the comparison. -/
theorem log_trace_upper {x : Chord} {det j₂ e : ℝ} (hu : 0 < x.u)
    (hcomp : 1 ≤ 1 / (x.u * det)) (hj₂ : j₂ ≤ 5.49 * x.z)
    (ht : x.H - log det ≤ (1 / 2 + e) * j₂) (he : 0 ≤ 1 / 2 + e) :
    x.H + log x.u ≤ (2.745 + 5.49 * e) * x.z := by
  have hp : 0 < x.u * det := one_div_pos.mp (zero_lt_one.trans_le hcomp)
  have hdet := pos_of_mul_pos_right hp hu.le
  have hp' : x.u * det ≤ 1 := by simpa using (le_div_iff₀ hp).mp hcomp
  have hlog := log_le_log hp hp'
  rw [log_mul hu.ne' hdet.ne', log_one] at hlog
  linarith only [hlog, ht, mul_le_mul_of_nonneg_left hj₂ he]

section Inputs

open Asymptotics

variable {ι : Type*} {l : Filter ι} {n : ι → ℝ} {x : ι → Chord}
    {det j₂ e : ι → ℝ}

/-- Eventual scalar inequalities and asymptotic bounds, intended for use on
`smallVolume l x`. In the geometric argument, `det` represents `det C` and
`j₂` represents `tr(J²)` for the matrix `J = 1 - C⁻¹`. -/
structure TraceEstimates (l : Filter ι) (x : ι → Chord) (det j₂ e : ι → ℝ) : Prop where
  comparison : ∀ᶠ i in l, 1 ≤ 1 / ((x i).u * det i)
  square : ∀ᶠ i in l, j₂ i ≤ 5.49 * (x i).z
  taylor : ∀ᶠ i in l, (x i).H - log (det i) ≤ (1 / 2 + e i) * j₂ i
  remainder : e =O[l] (fun i ↦ (x i).D)
  difference : (fun i ↦ (x i).H - (x i).J) =O[l] (fun i ↦ (x i).z)

/-- Any limiting coefficient below three suffices. -/
theorem LogBound.of_tendsto {a : ι → ℝ} {b : ℝ} (hb : b < 3) (ha : Tendsto a l (𝓝 b))
    (hz : ∀ᶠ i in l, 0 ≤ (x i).z)
    (hu : ∀ᶠ i in l, (x i).H + log (x i).u ≤ a i * (x i).z) :
    LogBound l x := by
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  refine ⟨c, hc', ?_⟩
  filter_upwards [ha.eventually (gt_mem_nhds hc), hz, hu] with i hi hz' hu'
  exact hu'.trans (mul_le_mul_of_nonneg_right hi.le hz')

theorem TraceEstimates.eventually_log_trace_upper (ht : TraceEstimates l x det j₂ e)
    (hm : ∀ᶠ i in l, Moments (x i)) (hd : Tendsto (fun i ↦ (x i).D) l (𝓝 0)) :
    ∀ᶠ i in l, (x i).H + log (x i).u ≤ (2.745 + 5.49 * e i) * (x i).z := by
  have he := ht.remainder.trans_tendsto hd
  filter_upwards [hm, ht.comparison, ht.square, ht.taylor,
    he.eventually (lt_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with i h hc hj htr hi
  exact log_trace_upper h.u_pos hc hj htr (by linarith)

theorem TraceEstimates.toTraceBounds (ht : TraceEstimates l x det j₂ e)
    (hm : ∀ᶠ i in l, Moments (x i)) (hd : Tendsto (fun i ↦ (x i).D) l (𝓝 0)) :
    TraceBounds l x := by
  have he := ht.remainder.trans_tendsto hd
  have ha : Tendsto (fun i ↦ 2.745 + 5.49 * e i) l (𝓝 2.745) := by
    simpa using (he.const_mul 5.49).const_add 2.745
  refine ⟨LogBound.of_tendsto (by norm_num : (2.745 : ℝ) < 3) ha
    (hm.mono fun _ h ↦ h.z_pos.le) (ht.eventually_log_trace_upper hm hd), ?_⟩
  intro ε hε
  exact ((ht.difference.trans_tendsto (tendsto_z hm hd)).eventually
    (gt_mem_nhds hε)).mono fun _ h ↦ h.le

/-- Alternative input for pointwise matrix estimates with fixed constants.
Only an upper bound on the trace difference is needed. -/
theorem TraceBounds.of_uniform {δ c C K : ℝ} (hδ : 0 < δ) (hc : c < 3)
    (hm : ∀ᶠ i in l, Moments (x i))
    (ht : ∀ᶠ i in l, (x i).D < δ →
      (x i).H + log (x i).u ≤ (c + C * (x i).D) * (x i).z ∧
      (x i).H - (x i).J ≤ K * (x i).z) :
    TraceBounds (smallVolume l x) x := by
  have hd := tendsto_D_smallVolume l x
  have hl : smallVolume l x ≤ l := inf_le_left
  have hsmall := (hd.eventually (gt_mem_nhds hδ)).mp (ht.filter_mono hl)
  have ha : Tendsto (fun i ↦ c + C * (x i).D) (smallVolume l x) (𝓝 c) := by
    simpa using (hd.const_mul C).const_add c
  refine ⟨LogBound.of_tendsto hc ha ((hm.filter_mono hl).mono fun _ h ↦ h.z_pos.le)
    (hsmall.mono fun _ h ↦ h.1), ?_⟩
  have hz : Tendsto (fun i ↦ K * (x i).z) (smallVolume l x) (𝓝 0) := by
    simpa using (tendsto_z (hm.filter_mono hl) hd).const_mul K
  intro ε hε
  filter_upwards [hsmall, hz.eventually (gt_mem_nhds hε)] with i h hi
  exact h.2.trans hi.le

theorem WeightedBound.of_tendsto (he : Tendsto e l (𝓝 0))
    (hw : ∀ᶠ i in l, (x i).corner ≤ (√0.596 + e i) * √(n i - 1)) :
    WeightedBound l n x := by
  intro a ha
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr ha)), hw] with i hi h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))

/-- Form for sequences indexed by the base dimension `h = n - 1`. -/
theorem WeightedBound.of_base_dimension {h : ι → ℕ}
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (x i).corner ≤ (√0.596 + ε) * √(h i : ℝ)) :
    WeightedBound l (fun i ↦ (h i : ℝ) + 1) x := by
  intro a ha
  simpa using hw (a - √0.596) (sub_pos.mpr ha)

/-- Application to stationary chords in arbitrary dimensions `h i + 1 → ∞`.
The real inequality is strict at the decimal endpoint. The liminf lies in the
extended reals so the statement also covers sequences escaping to infinity. -/
theorem application_to_stationary_chords {h : ι → ℕ} (hh : Tendsto h l atTop)
    (hm : ∀ᶠ i in l, Moments (x i)) (ht : TraceEstimates (smallVolume l x) x det j₂ e)
    (hj : ∀ᶠ i in l, (x i).J = (x i).D * (x i).corner)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (x i).corner ≤ (√0.596 + ε) * √(h i : ℝ)) :
    2.064 < 2 * s0 / √0.596 ∧
    ((2 * s0 / √0.596 : ℝ) : EReal) ≤
      liminf (fun i ↦ (↑(√((h i : ℝ) + 1) * (x i).D) : EReal)) l := by
  have hn : Tendsto (fun i ↦ (h i : ℝ) + 1) l atTop :=
    tendsto_atTop_add_const_right l (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hh)
  exact ⟨decimal_bound, le_liminf_scaled hn hm
    (ht.toTraceBounds (hm.filter_mono inf_le_left) (tendsto_D_smallVolume l x))
    hj (WeightedBound.of_base_dimension hw)⟩

end Inputs

/-! ## Passage to the infimum of feasible fractions -/

section Infimum

variable {ι : Type*} {h : ι → ℕ} {D : ι → ℝ} {S : ℕ → Set ℝ} {b : ℝ}

/-- Apply the chord result along `comap h atTop` on the type of all feasible
chords. Every eventual lower bound then holds simultaneously for all chords
in each sufficiently large dimension. This permits taking the infimum directly.
The inserted value one implements the empty-class convention. -/
theorem eventually_le_scaled_sInf
    (cover : ∀ᶠ k : ℕ in atTop, ∀ q ∈ S k, ∃ i, h i = k ∧ D i = q)
    (hlim : (b : EReal) ≤
      liminf (fun i ↦ (↑(√((h i : ℝ) + 1) * D i) : EReal)) (comap h atTop))
    {c : ℝ} (hc : c < b) :
    ∀ᶠ k : ℕ in atTop, c ≤ √((k : ℝ) + 1) * sInf (insert 1 (S k)) := by
  have hlt := eventually_comap.mp (eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr hc).trans_le hlim))
  have hs : Tendsto (fun k : ℕ ↦ √((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [cover, hlt, hs.eventually (eventually_ge_atTop c)] with k hk hk' hc'
  have hp : 0 < √((k : ℝ) + 1) := by positivity
  rw [mul_comm, ← div_le_iff₀ hp]
  apply le_csInf (insert_nonempty 1 (S k))
  intro q hq
  rw [div_le_iff₀ hp, mul_comm]
  rcases mem_insert_iff.mp hq with rfl | hq
  · simpa using hc'
  obtain ⟨i, hi, rfl⟩ := hk q hq
  simpa only [hi] using (EReal.coe_lt_coe_iff.mp (hk' i hi)).le

/-- Real-valued threshold version. An eventual upper estimate from the upper
construction implies the coboundedness hypothesis. -/
theorem le_liminf_scaled_sInf
    (cover : ∀ᶠ k : ℕ in atTop, ∀ q ∈ S k, ∃ i, h i = k ∧ D i = q)
    (hlim : (b : EReal) ≤
      liminf (fun i ↦ (↑(√((h i : ℝ) + 1) * D i) : EReal)) (comap h atTop))
    (hb : IsCoboundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ √((k : ℝ) + 1) * sInf (insert 1 (S k)))) :
    b ≤ liminf (fun k : ℕ ↦ √((k : ℝ) + 1) * sInf (insert 1 (S k))) atTop := by
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  exact hc.not_ge (le_liminf_of_le hb (eventually_le_scaled_sInf cover hlim hc'))

end Infimum

end Stationary.Lower
