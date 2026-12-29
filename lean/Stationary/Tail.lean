-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.Definitions
public import Segments.Berwald
public import Segments.ForwardWeighted
public import Segments.Gamma
public import Segments.Ext.TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

@[expose] public section

noncomputable section
namespace Stationary.Tail

open Set MeasureTheory Filter Segments
open scoped Topology

/-!
# Section 3: Integration, truncation, tail estimate, and final asymptotic

This module formalizes the integration and asymptotic argument at the end of
Proposition 3.1 (`Stationary.Weighted`):
1. Scale parameters `cL` and `bParam`, and matrix trace/quadratic estimates from
   Frobenius deviation `tr((C - I)²) ≤ c_L²`.
2. Log-concave survival profiles `S`, submultiplicativity `S(s + t) ≤ S(s) S(t)`,
   half-argument bound `√S(t) ≤ S(t/2)`, and truncation at `T = sup {V ≤ L}`.
3. Residual integral `G(t) = ∫_t^M S`, right-derivative hazard `p = V'_+`, tangent
   bound `G p ≤ S` (and `0 < 1 - r p ≤ 1`), and submultiplicative tail integral
   `∫_T^M √S ≤ e^{-L/2} ∫_0^M √S ≤ 2 e^{-L/2}`.
4. Bulk integral inequality `-∫_0^T S m ≤ ∫_0^T G (-m')_+ ≤ √(2/5) + 2(1 + c_L/√h)/b`
   from `∫_0^T S v ≤ √(2/5)`, `m(0) = 0`, and the derivative/trace bound.
5. Geometric realization on origin-symmetric convex bodies `Q ⊂ ℝ^h` with isotropic
   covariance: superlevel bodies `B_t`, log-concavity and continuity of `S`, layer
   integration `-𝔼[f Y] = -∫_0^M S m`, Cauchy–Schwarz `|S m| ≤ √S`, `m(0) = 0` and
   continuity of `m` at `0`, and conditional covariance Frobenius bound from
   `Inputs.QuadraticVariance`.
6. Double limit `h → ∞` at fixed `L > 0` followed by `L → ∞`, yielding `√0.596`
   via `1.49 * (2 / 5) = 0.596`, and deduction of `Stationary.Weighted` from
   explicit upstream section-regularity/ODE hypotheses.
-/

/-! ## Parameters and matrix Frobenius-to-trace bounds -/

/-- Frobenius deviation bound `c_L = √(5.49 (e^L - 1))` on `{V ≤ L}`. -/
def cL (L : ℝ) : ℝ := Real.sqrt (5.49 * (Real.exp L - 1))

/-- Normalization scale `b(h, L)` defined by
`b² - 1 = 1.49 h + 2.98 c_L √h + 5.49 c_L²`. -/
def bParam (h L : ℝ) : ℝ :=
  Real.sqrt (1 + 1.49 * h + 2.98 * cL L * Real.sqrt h + 5.49 * cL L ^ 2)

/-- Weighted speed `v = r * (-m' - c)_+`. -/
def speed (r m' c : ℝ) : ℝ := r * max (-m' - c) 0

theorem cL_nonneg (L : ℝ) : 0 ≤ cL L := Real.sqrt_nonneg _

theorem cL_sq {L : ℝ} (hL : 0 ≤ L) : cL L ^ 2 = 5.49 * (Real.exp L - 1) := by
  have hexp : 0 ≤ Real.exp L - 1 := sub_nonneg.mpr (Real.one_le_exp hL)
  exact Real.sq_sqrt (by positivity)

theorem bParam_sq {h L : ℝ} (hh : 0 ≤ h) :
    bParam h L ^ 2 = 1 + 1.49 * h + 2.98 * cL L * Real.sqrt h + 5.49 * cL L ^ 2 := by
  have hc := cL_nonneg L
  have hs := Real.sqrt_nonneg h
  exact Real.sq_sqrt (by positivity)

theorem bParam_ge_one {h L : ℝ} (hh : 0 ≤ h) : 1 ≤ bParam h L := by
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  have hc := cL_nonneg L
  have hs := Real.sqrt_nonneg h
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.49) hh,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2.98) hc) hs,
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 5.49) (sq_nonneg (cL L))]

theorem bParam_pos {h L : ℝ} (hh : 0 ≤ h) : 0 < bParam h L :=
  lt_of_lt_of_le zero_lt_one (bParam_ge_one hh)

theorem bParam_sq_sub_one {h L : ℝ} (hh : 0 ≤ h) :
    bParam h L ^ 2 - 1 = 1.49 * h + 2.98 * cL L * Real.sqrt h + 5.49 * cL L ^ 2 := by
  linarith [bParam_sq (L := L) hh]

theorem symm_trace_mul_self {d : ℕ} {Δ : Mat d} (hΔ : Δ.IsSymm) :
    (Δ * Δ).trace = ∑ i : Fin d, ∑ j : Fin d, Δ i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hΔ.apply j i, sq]

private theorem fin_sum_sq_le {d : ℕ} (a : Fin d → ℝ) :
    (∑ i : Fin d, a i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) a
  simpa using h

theorem symm_trace_sq_le {d : ℕ} {Δ : Mat d} (hΔ : Δ.IsSymm) :
    Δ.trace ^ 2 ≤ (d : ℝ) * (Δ * Δ).trace := by
  have hdiag : ∑ i : Fin d, Δ i i ^ 2 ≤ (Δ * Δ).trace := by
    rw [symm_trace_mul_self hΔ]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg (Δ i j)) (Finset.mem_univ i)
  have hcs : Δ.trace ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, Δ i i ^ 2 :=
    fin_sum_sq_le (fun i => Δ i i)
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d))

theorem trace_sub_dim_sq_le {d : ℕ} {C : Mat d} (hC : C.IsSymm) :
    (C.trace - (d : ℝ)) ^ 2 ≤ (d : ℝ) * ((C - 1) * (C - 1)).trace := by
  have htr : (C - (1 : Mat d)).trace = C.trace - (d : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  rw [← htr]
  exact symm_trace_sq_le (hC.sub Matrix.isSymm_one)

theorem trace_le_of_frob {d : ℕ} {C : Mat d} {c : ℝ} (hC : C.IsSymm) (hc : 0 ≤ c)
    (hf : ((C - 1) * (C - 1)).trace ≤ c ^ 2) :
    C.trace ≤ (d : ℝ) + c * Real.sqrt d := by
  have hsq : (C.trace - (d : ℝ)) ^ 2 ≤ (c * Real.sqrt d) ^ 2 := by
    calc
      (C.trace - (d : ℝ)) ^ 2 ≤ (d : ℝ) * ((C - 1) * (C - 1)).trace :=
        trace_sub_dim_sq_le hC
      _ ≤ (d : ℝ) * c ^ 2 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg d)
      _ = (c * Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
  have habs := abs_le_of_sq_le_sq hsq (mul_nonneg hc (Real.sqrt_nonneg d))
  linarith [(abs_le.mp habs).2]

theorem quad_combination_le_bParam_sq_sub_one {d : ℕ} {C : Mat d} {L : ℝ}
    (hd : 1 ≤ d) (hC : C.IsSymm) (hf : ((C - 1) * (C - 1)).trace ≤ cL L ^ 2) :
    5.49 * (C * C).trace - 4 * C.trace ^ 2 / (d : ℝ) ≤ bParam d L ^ 2 - 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hd
  let Δ : Mat d := C - 1
  have hC_eq : C = 1 + Δ := by simp [Δ]
  have hΔ_tr : Δ.trace = C.trace - (d : ℝ) := by
    simp [Δ, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have hCC : (C * C).trace = (d : ℝ) + 2 * Δ.trace + (Δ * Δ).trace := by
    have hmul : C * C = (1 : Mat d) + (Δ + Δ) + Δ * Δ := by
      rw [hC_eq]
      noncomm_ring
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin]
    ring
  have htr_sq : 4 * ((d : ℝ) + 2 * Δ.trace) ≤ 4 * C.trace ^ 2 / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hct : C.trace = (d : ℝ) + Δ.trace := by linarith [hΔ_tr]
    rw [hct]
    nlinarith [sq_nonneg Δ.trace]
  have htr_le : Δ.trace ≤ cL L * Real.sqrt d := by
    linarith [trace_le_of_frob hC (cL_nonneg L) hf, hΔ_tr]
  rw [bParam_sq_sub_one (Nat.cast_nonneg d), hCC]
  have hf' : (Δ * Δ).trace ≤ cL L ^ 2 := hf
  linarith

/-! ## Log-concave survival, truncation, and submultiplicativity -/

/-- A log-concave survival function on `[0, M]` with `S(0) = 1`, positive on `[0, M)`,
continuous at `0`, antitone on `[0, ∞)`, and vanishing strictly past `M`. -/
structure SurvivalProfile (S : ℝ → ℝ) (M : ℝ) : Prop where
  M_pos : 0 < M
  at_zero : S 0 = 1
  pos_Ico : ∀ t ∈ Ico 0 M, 0 < S t
  nonneg : ∀ t, 0 ≤ t → 0 ≤ S t
  antitone : AntitoneOn S (Ici 0)
  zero_gt : ∀ t, M < t → S t = 0
  log_concave : ConcaveOn ℝ (Ico 0 M) (fun t => Real.log (S t))
  cont_zero : ContinuousWithinAt S (Ici 0) 0

/-- Residual integral `G(t) = ∫_t^M S(u) du`. -/
def residual (S : ℝ → ℝ) (M t : ℝ) : ℝ := ∫ u in t..M, S u

/-- Right derivative `p(t) = V'_+(t)` of `V(u) = -log S(u)`. -/
def hazard (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun u => -Real.log (S u)) (Ioi t) t

namespace SurvivalProfile

variable {S : ℝ → ℝ} {M : ℝ}

/-- Construct a `SurvivalProfile` for `M > 0` and `S` right-continuous at zero with
`S 0 = 1`. Assume log-concavity, `0 < S t ≤ 1` and `0 ≤ S M ≤ S t` on `[0, M)`,
and vanishing beyond `M`. These conditions imply antitonicity on `[0, ∞)`. -/
theorem of_le_one (hM : 0 < M) (h0 : S 0 = 1)
    (hpos : ∀ t ∈ Ico 0 M, 0 < S t) (hle1 : ∀ t ∈ Ico 0 M, S t ≤ 1)
    (hSM0 : 0 ≤ S M) (hSM : ∀ t ∈ Ico 0 M, S M ≤ S t)
    (hzero : ∀ t, M < t → S t = 0)
    (hlog : ConcaveOn ℝ (Ico 0 M) (fun t => Real.log (S t)))
    (hcont0 : ContinuousWithinAt S (Ici 0) 0) :
    SurvivalProfile S M := by
  have hanti_Ico : AntitoneOn S (Ico 0 M) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    have ht0 : 0 < t := lt_of_le_of_lt hs.1 hlt
    have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht0).mpr hst)
    have hb : 0 ≤ s / t := div_nonneg hs.1 ht0.le
    have hab : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
    have hcomb : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ht0.ne']
    have hconc := hlog.2 ⟨le_rfl, hM⟩ ht ha hb hab
    dsimp only at hconc
    rw [hcomb, h0, Real.log_one, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconc
    have hlog_nonpos : Real.log (S t) ≤ 0 := Real.log_nonpos (hpos t ht).le (hle1 t ht)
    have hlog_le : Real.log (S t) ≤ Real.log (S s) := by
      have hmul : Real.log (S t) ≤ (s / t) * Real.log (S t) := by
        nlinarith [ha, hlog_nonpos]
      exact hmul.trans hconc
    exact (Real.log_le_log_iff (hpos t ht) (hpos s hs)).mp hlog_le
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ S t := by
    intro t ht
    rcases lt_trichotomy t M with hlt | rfl | hgt
    · exact (hpos t ⟨ht, hlt⟩).le
    · exact hSM0
    · rw [hzero t hgt]
  refine ⟨hM, h0, hpos, hnonneg, ?_, hzero, hlog, hcont0⟩
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  rcases lt_trichotomy t M with htM | rfl | htM
  · exact hanti_Ico ⟨hs, hst.trans_lt htM⟩ ⟨ht, htM⟩ hst
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact hSM s ⟨hs, hlt⟩
  · rw [hzero t htM]
    exact hnonneg s hs

theorem le_one (hS : SurvivalProfile S M) {t : ℝ} (ht : 0 ≤ t) : S t ≤ 1 := by
  rw [← hS.at_zero]
  exact hS.antitone (le_rfl : (0 : ℝ) ≤ 0) ht ht

theorem continuousOn_Ioo (hS : SurvivalProfile S M) : ContinuousOn S (Ioo 0 M) := by
  have hlog_open : ConcaveOn ℝ (Ioo 0 M) (fun t => Real.log (S t)) :=
    hS.log_concave.subset Ioo_subset_Ico_self (convex_Ioo 0 M)
  have hcont_log : ContinuousOn (fun t => Real.log (S t)) (Ioo 0 M) :=
    hlog_open.continuousOn isOpen_Ioo
  exact (Real.continuous_exp.comp_continuousOn hcont_log).congr fun t ht =>
    (Real.exp_log (hS.pos_Ico t (Ioo_subset_Ico_self ht))).symm

theorem continuousAt_of_mem_Ioo (hS : SurvivalProfile S M) {t : ℝ} (ht : t ∈ Ioo 0 M) :
    ContinuousAt S t :=
  hS.continuousOn_Ioo.continuousAt (Ioo_mem_nhds ht.1 ht.2)

theorem continuousOn_Ico (hS : SurvivalProfile S M) : ContinuousOn S (Ico 0 M) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hS.cont_zero.mono Ico_subset_Ici_self
  · exact (hS.continuousAt_of_mem_Ioo ⟨ht0, ht.2⟩).continuousWithinAt

theorem convexOn_neg_log (hS : SurvivalProfile S M) :
    ConvexOn ℝ (Ico 0 M) (fun t => -Real.log (S t)) :=
  hS.log_concave.neg

theorem continuousOn_neg_log (hS : SurvivalProfile S M) :
    ContinuousOn (fun t => -Real.log (S t)) (Ico 0 M) := by
  refine ContinuousOn.neg ?_
  exact hS.continuousOn_Ico.log fun t ht => (hS.pos_Ico t ht).ne'

theorem monotoneOn_neg_log (hS : SurvivalProfile S M) :
    MonotoneOn (fun t => -Real.log (S t)) (Ico 0 M) := by
  intro s hs t ht hst
  exact neg_le_neg (Real.log_le_log (hS.pos_Ico t ht)
    (hS.antitone hs.1 ht.1 hst))

theorem neg_log_nonneg (hS : SurvivalProfile S M) {t : ℝ} (ht : t ∈ Ico 0 M) :
    0 ≤ -Real.log (S t) := by
  have h0 : -Real.log (S 0) = 0 := by simp [hS.at_zero]
  rw [← h0]
  exact hS.monotoneOn_neg_log ⟨le_rfl, hS.M_pos⟩ ht ht.1

/-- Submultiplicativity `S(s + t) ≤ S(s) S(t)` for all nonnegative `s, t`. -/
theorem submult (hS : SurvivalProfile S M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S (s + t) ≤ S s * S t := by
  have h_lt : ∀ {u v : ℝ}, 0 < u → 0 < v → u + v < M → S (u + v) ≤ S u * S v := by
    intro u v hu hv huv
    have huv_pos : 0 < u + v := add_pos hu hv
    let a := u / (u + v)
    let b := v / (u + v)
    have ha : 0 ≤ a := div_nonneg hu.le huv_pos.le
    have hb : 0 ≤ b := div_nonneg hv.le huv_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_self huv_pos.ne']
    have h0_mem : (0 : ℝ) ∈ Ico 0 M := ⟨le_rfl, hS.M_pos⟩
    have huv_mem : u + v ∈ Ico 0 M := ⟨huv_pos.le, huv⟩
    have hcomb1 : b • (0 : ℝ) + a • (u + v) = u := by
      dsimp [a]
      simp [div_mul_cancel₀ _ huv_pos.ne']
    have hcomb2 : a • (0 : ℝ) + b • (u + v) = v := by
      dsimp [b]
      simp [div_mul_cancel₀ _ huv_pos.ne']
    have hc1 := hS.log_concave.2 h0_mem huv_mem hb ha (by linarith)
    have hc2 := hS.log_concave.2 h0_mem huv_mem ha hb hab
    dsimp only at hc1 hc2
    rw [hcomb1, hS.at_zero, Real.log_one, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hc1
    rw [hcomb2, hS.at_zero, Real.log_one, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hc2
    have hsum : Real.log (S (u + v)) ≤ Real.log (S u * S v) := by
      rw [Real.log_mul (hS.pos_Ico u ⟨hu.le, by linarith⟩).ne'
        (hS.pos_Ico v ⟨hv.le, by linarith⟩).ne']
      calc
        Real.log (S (u + v)) = (a + b) * Real.log (S (u + v)) := by rw [hab, one_mul]
        _ = a * Real.log (S (u + v)) + b * Real.log (S (u + v)) := add_mul a b _
        _ ≤ Real.log (S u) + Real.log (S v) := add_le_add hc1 hc2
    exact (Real.log_le_log_iff (hS.pos_Ico (u + v) huv_mem)
      (mul_pos (hS.pos_Ico u ⟨hu.le, by linarith⟩)
        (hS.pos_Ico v ⟨hv.le, by linarith⟩))).mp hsum
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hS.at_zero]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hS.at_zero]
  rcases lt_trichotomy (s + t) M with hlt | heq | hgt
  · exact h_lt hs_pos ht_pos hlt
  · have ht_mem : t ∈ Ioo 0 M := ⟨ht_pos, by linarith⟩
    have htend : Tendsto (fun ε => S s * S (t - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (S s * S t)) := by
      have hsub : Tendsto (fun ε : ℝ => t - ε) (𝓝 (0 : ℝ)) (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hsub
      exact tendsto_const_nhds.mul
        ((hS.continuousAt_of_mem_Ioo ht_mem).tendsto.comp (hsub.mono_left nhdsWithin_le_nhds))
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    have htε_pos : 0 < t - ε := sub_pos.mpr hε.2
    have hstε_lt : s + (t - ε) < M := by linarith [hε.1, heq]
    calc
      S (s + t) ≤ S (s + (t - ε)) :=
        hS.antitone (show (0 : ℝ) ≤ s + (t - ε) by linarith)
          (show (0 : ℝ) ≤ s + t by linarith) (by linarith [hε.1])
      _ ≤ S s * S (t - ε) := h_lt hs_pos htε_pos hstε_lt
  · rw [hS.zero_gt (s + t) hgt]
    exact mul_nonneg (hS.nonneg s hs) (hS.nonneg t ht)

/-- Half-argument bound `√S(t) ≤ S(t / 2)` for all `t ≥ 0`. -/
theorem sqrt_le_half (hS : SurvivalProfile S M) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (S t) ≤ S (t / 2) := by
  have hhalf : 0 ≤ t / 2 := by linarith
  have h := hS.submult hhalf hhalf
  rw [add_halves, ← sq] at h
  exact Real.sqrt_le_iff.mpr ⟨hS.nonneg _ hhalf, h⟩

/-- Right endpoint `T = sup {t ∈ [0, M) | -log S(t) ≤ L}` of the initial interval `{V ≤ L}`. -/
def cutoff (_hS : SurvivalProfile S M) (L : ℝ) : ℝ :=
  sSup {t ∈ Ico 0 M | -Real.log (S t) ≤ L}

theorem zero_mem_sublevel (hS : SurvivalProfile S M) {L : ℝ} (hL : 0 ≤ L) :
    (0 : ℝ) ∈ {t ∈ Ico 0 M | -Real.log (S t) ≤ L} := by
  refine ⟨⟨le_rfl, hS.M_pos⟩, ?_⟩
  simp [hS.at_zero, hL]

theorem bddAbove_sublevel (_hS : SurvivalProfile S M) (L : ℝ) :
    BddAbove {t ∈ Ico 0 M | -Real.log (S t) ≤ L} :=
  ⟨M, fun _ ht => ht.1.2.le⟩

theorem cutoff_le (hS : SurvivalProfile S M) {L : ℝ} (hL : 0 ≤ L) :
    hS.cutoff L ≤ M :=
  csSup_le ⟨0, hS.zero_mem_sublevel hL⟩ fun _ ht => ht.1.2.le

theorem cutoff_pos (hS : SurvivalProfile S M) {L : ℝ} (hL : 0 < L) :
    0 < hS.cutoff L := by
  have hcont : ContinuousWithinAt (fun t => -Real.log (S t)) (Ioi 0) 0 := by
    have hc := hS.continuousOn_neg_log 0 ⟨le_rfl, hS.M_pos⟩
    exact hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioo_mem_nhdsGT hS.M_pos)
      Ioo_subset_Ico_self)
  have h0 : (fun t => -Real.log (S t)) 0 < L := by simp [hS.at_zero, hL]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), -Real.log (S t) < L ∧ t ∈ Ioo 0 M :=
    (hcont.eventually (gt_mem_nhds h0)).and (Ioo_mem_nhdsGT hS.M_pos)
  obtain ⟨u, huL, hu_mem⟩ := hev.exists
  exact hu_mem.1.trans_le
    (le_csSup (hS.bddAbove_sublevel L) ⟨Ioo_subset_Ico_self hu_mem, huL.le⟩)

theorem neg_log_le_of_lt_cutoff (hS : SurvivalProfile S M) {L t : ℝ}
    (hL : 0 < L) (ht0 : 0 ≤ t) (ht : t < hS.cutoff L) :
    -Real.log (S t) ≤ L := by
  obtain ⟨u, hu_mem, htu⟩ := (lt_csSup_iff (hS.bddAbove_sublevel L)
    ⟨0, hS.zero_mem_sublevel hL.le⟩).mp ht
  exact (hS.monotoneOn_neg_log ⟨ht0, htu.trans hu_mem.1.2⟩ hu_mem.1 htu.le).trans hu_mem.2

theorem exp_neg_le_of_lt_cutoff (hS : SurvivalProfile S M) {L t : ℝ}
    (hL : 0 < L) (ht0 : 0 ≤ t) (ht : t < hS.cutoff L) :
    Real.exp (-L) ≤ S t := by
  have htM : t < M := ht.trans_le (hS.cutoff_le hL.le)
  have hlog := neg_le.mp (hS.neg_log_le_of_lt_cutoff hL ht0 ht)
  simpa [Real.exp_log (hS.pos_Ico t ⟨ht0, htM⟩)] using Real.exp_le_exp.mpr hlog

theorem lt_neg_log_of_cutoff_lt (hS : SurvivalProfile S M) {L t : ℝ}
    (hL : 0 < L) (ht : hS.cutoff L < t) (htM : t < M) :
    L < -Real.log (S t) := by
  by_contra! hle
  have ht0 : 0 ≤ t := (hS.cutoff_pos hL).le.trans ht.le
  exact ht.not_ge (le_csSup (hS.bddAbove_sublevel L) ⟨⟨ht0, htM⟩, hle⟩)

theorem survival_cutoff_eq (hS : SurvivalProfile S M) {L : ℝ}
    (hL : 0 < L) (hTM : hS.cutoff L < M) :
    -Real.log (S (hS.cutoff L)) = L ∧ S (hS.cutoff L) = Real.exp (-L) := by
  let T := hS.cutoff L
  have hT_pos : 0 < T := hS.cutoff_pos hL
  have hcont : ContinuousAt (fun t => -Real.log (S t)) T :=
    hS.continuousOn_neg_log.continuousAt (Ico_mem_nhds hT_pos hTM)
  have hle : -Real.log (S T) ≤ L := by
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))) ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    exact hS.neg_log_le_of_lt_cutoff hL ht.1.le ht.2
  have hge : L ≤ -Real.log (S T) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi T))) ?_
    filter_upwards [Ioo_mem_nhdsGT hTM] with t ht
    exact (hS.lt_neg_log_of_cutoff_lt hL ht.1 ht.2).le
  have heq : -Real.log (S T) = L := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  have hlog : Real.log (S T) = -L := by linarith
  rw [← hlog, Real.exp_log (hS.pos_Ico T ⟨hT_pos.le, hTM⟩)]

/-! ## Residual integral `G`, hazard `p = V'_+`, tangent bound, and tail integral -/

theorem intervalIntegrable_survival (hS : SurvivalProfile S M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable S volume a b := by
  refine (hS.antitone.mono ?_).intervalIntegrable
  intro t ht
  exact (le_min ha hb).trans ht.1

theorem intervalIntegrable_sqrt_survival (hS : SurvivalProfile S M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => Real.sqrt (S t)) volume a b := by
  have hanti : AntitoneOn (fun t => Real.sqrt (S t)) (Ici 0) :=
    fun _ hs _ ht hst => Real.sqrt_le_sqrt (hS.antitone hs ht hst)
  refine (hanti.mono ?_).intervalIntegrable
  intro t ht
  exact (le_min ha hb).trans ht.1

theorem integrableOn_survival_Icc (hS : SurvivalProfile S M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn S (Icc a b) volume := by
  have hi := (hS.intervalIntegrable_survival ha (ha.trans hab)).1
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem residual_self (S : ℝ → ℝ) (M : ℝ) : residual S M M = 0 :=
  intervalIntegral.integral_same

theorem residual_nonneg (hS : SurvivalProfile S M) {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    0 ≤ residual S M t :=
  intervalIntegral.integral_nonneg htM fun u hu => hS.nonneg u (ht0.trans hu.1)

theorem residual_antitoneOn (hS : SurvivalProfile S M) :
    AntitoneOn (residual S M) (Icc 0 M) := by
  intro s hs t ht hst
  have hi_sM := hS.intervalIntegrable_survival hs.1 hS.M_pos.le
  have hi_st := hS.intervalIntegrable_survival hs.1 ht.1
  have hi_tM := hS.intervalIntegrable_survival ht.1 hS.M_pos.le
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi_st hi_tM).symm
  change residual S M s = (∫ u in s..t, S u) + residual S M t at hsplit
  have hpos : 0 ≤ ∫ u in s..t, S u :=
    intervalIntegral.integral_nonneg hst fun u hu => hS.nonneg u (hs.1.trans hu.1)
  linarith

theorem hasDerivAt_residual (hS : SurvivalProfile S M) {t : ℝ} (ht : t ∈ Ioo 0 M) :
    HasDerivAt (residual S M) (-S t) t := by
  have hloc : residual S M =ᶠ[𝓝 t]
      fun x => (∫ u in (0 : ℝ)..M, S u) - ∫ u in (0 : ℝ)..x, S u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    dsimp [residual]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hS.intervalIntegrable_survival le_rfl hx.1.le)
      (hS.intervalIntegrable_survival hx.1.le hS.M_pos.le)
    linarith
  have hd : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, S u) (S t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hS.intervalIntegrable_survival le_rfl ht.1.le)
      ⟨Icc 0 M, Icc_mem_nhds ht.1 ht.2,
        (hS.integrableOn_survival_Icc le_rfl hS.M_pos.le).aestronglyMeasurable⟩
      (hS.continuousAt_of_mem_Ioo ht)
  simpa using ((hasDerivAt_const t (∫ u in (0 : ℝ)..M, S u)).sub hd).congr_of_eventuallyEq hloc

/-- From submultiplicativity and `∫_0^M S ≤ 1`, we have `G(t) ≤ S(t)` (i.e. `r ≤ 1`). -/
theorem residual_le_survival (hS : SurvivalProfile S M)
    (hnorm : ∫ u in (0 : ℝ)..M, S u ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    residual S M t ≤ S t := by
  calc
    residual S M t = ∫ u in (0 : ℝ)..(M - t), S (u + t) := by
      dsimp [residual]
      have hadd := intervalIntegral.integral_comp_add_right S t (a := 0) (b := M - t)
      rw [zero_add, sub_add_cancel] at hadd
      exact hadd.symm
    _ ≤ ∫ u in (0 : ℝ)..(M - t), S t * S u := by
      refine intervalIntegral.integral_mono_on (sub_nonneg.mpr htM) ?_ ?_ fun u hu => ?_
      · have hanti : AntitoneOn (fun u => S (u + t)) (uIcc 0 (M - t)) := by
          intro x hx y hy hxy
          rw [uIcc_of_le (sub_nonneg.mpr htM)] at hx hy
          exact hS.antitone (show (0 : ℝ) ≤ x + t by linarith [hx.1])
            (show (0 : ℝ) ≤ y + t by linarith [hy.1]) (by linarith)
        exact hanti.intervalIntegrable
      · exact (hS.intervalIntegrable_survival le_rfl (sub_nonneg.mpr htM)).const_mul (S t)
      · simpa [add_comm, mul_comm] using hS.submult ht0 hu.1
    _ = S t * ∫ u in (0 : ℝ)..(M - t), S u := intervalIntegral.integral_const_mul _ _
    _ ≤ S t * ∫ u in (0 : ℝ)..M, S u := by
      refine mul_le_mul_of_nonneg_left ?_ (hS.nonneg t ht0)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hS.intervalIntegrable_survival le_rfl (sub_nonneg.mpr htM))
        (hS.intervalIntegrable_survival (sub_nonneg.mpr htM) hS.M_pos.le)
      have hrem : 0 ≤ ∫ u in (M - t)..M, S u :=
        intervalIntegral.integral_nonneg (by linarith) fun u hu =>
          hS.nonneg u (le_trans (sub_nonneg.mpr htM) hu.1)
      linarith
    _ ≤ S t * 1 := mul_le_mul_of_nonneg_left hnorm (hS.nonneg t ht0)
    _ = S t := mul_one _

/-- Right differentiability of `V = -log S` on `[0, M)` (including at `0`),
together with `0 ≤ p(t)` and the secant lower bound `p(t) ≤ slope V t u`. -/
theorem hasDerivWithinAt_hazard (hS : SurvivalProfile S M) {t : ℝ} (ht : t ∈ Ico 0 M) :
    HasDerivWithinAt (fun u => -Real.log (S u)) (hazard S t) (Ioi t) t ∧
      0 ≤ hazard S t ∧
      ∀ u ∈ Ioo t M, hazard S t ≤ slope (fun w => -Real.log (S w)) t u := by
  let V := fun u => -Real.log (S u)
  have hne : (Ioo t M).Nonempty := nonempty_Ioo.mpr ht.2
  have hmono_slope : MonotoneOn (slope V t) (Ioo t M) :=
    (hS.convexOn_neg_log.monotoneOn_slope_gt ht).mono fun u hu =>
      ⟨⟨ht.1.trans hu.1.le, hu.2⟩, hu.1⟩
  have hlow : ∀ y ∈ slope V t '' Ioo t M, 0 ≤ y := by
    rintro _ ⟨u, hu, rfl⟩
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr
      (hS.monotoneOn_neg_log ht ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1.le))
      (sub_pos.mpr hu.1).le
  have hbdd : BddBelow (slope V t '' Ioo t M) := ⟨0, hlow⟩
  have htend : Tendsto (slope V t) (𝓝[>] t) (𝓝 (sInf (slope V t '' Ioo t M))) :=
    hmono_slope.tendsto_nhdsWithin_Ioo_right hne hbdd
  have hderiv : HasDerivWithinAt V (sInf (slope V t '' Ioo t M)) (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    simpa [self_notMem_Ioi] using htend
  have heq : hazard S t = sInf (slope V t '' Ioo t M) :=
    hderiv.derivWithin (uniqueDiffWithinAt_Ioi t)
  refine ⟨heq ▸ hderiv, heq ▸ le_csInf (hne.image _) hlow, fun u hu => ?_⟩
  rw [heq]
  exact csInf_le hbdd ⟨u, hu, rfl⟩

theorem hazard_nonneg (hS : SurvivalProfile S M) {t : ℝ} (ht : t ∈ Ico 0 M) :
    0 ≤ hazard S t :=
  (hS.hasDerivWithinAt_hazard ht).2.1

theorem hazard_monotoneOn (hS : SurvivalProfile S M) :
    MonotoneOn (hazard S) (Ico 0 M) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  let V := fun u => -Real.log (S u)
  obtain ⟨hds, _, hsec_s⟩ := hS.hasDerivWithinAt_hazard hs
  obtain ⟨hdt, _, _⟩ := hS.hasDerivWithinAt_hazard ht
  have h1 : hazard S s ≤ slope V s t := hsec_s t ⟨hlt, ht.2⟩
  -- For every `u ∈ Ioo t M`, `slope V s t ≤ slope V t u` by convexity of `V`
  have h2 : slope V s t ≤ hazard S t := by
    have heq : hazard S t = derivWithin V (Ioi t) t := rfl
    have hne : (Ioo t M).Nonempty := nonempty_Ioo.mpr ht.2
    have hmono_slope : MonotoneOn (slope V t) (Ioo t M) :=
      (hS.convexOn_neg_log.monotoneOn_slope_gt ht).mono fun u hu =>
        ⟨⟨ht.1.trans hu.1.le, hu.2⟩, hu.1⟩
    have hbdd : BddBelow (slope V t '' Ioo t M) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr
        (hS.monotoneOn_neg_log ht ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1.le))
        (sub_pos.mpr hu.1).le
    have hinf : hazard S t = sInf (slope V t '' Ioo t M) := by
      have hd' : HasDerivWithinAt V (sInf (slope V t '' Ioo t M)) (Ioi t) t := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        simpa [self_notMem_Ioi] using hmono_slope.tendsto_nhdsWithin_Ioo_right hne hbdd
      exact (hdt.derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans
        (hd'.derivWithin (uniqueDiffWithinAt_Ioi t))
    rw [hinf]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [slope_def_field, slope_def_field]
    exact hS.convexOn_neg_log.slope_mono_adjacent hs ⟨ht.1.trans hu.1.le, hu.2⟩ hlt hu.1
  exact h1.trans h2

/-- Almost everywhere on `(0, M)`, `V = -log S` is two-sided differentiable with derivative
`p(t) = hazard S t`, and `S` has derivative `-p(t) S(t)`. -/
theorem ae_hasDerivAt_neg_log_and_survival (hS : SurvivalProfile S M) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 M →
      HasDerivAt (fun u => -Real.log (S u)) (hazard S t) t ∧
        HasDerivAt S (-hazard S t * S t) t := by
  let V := fun u => -Real.log (S u)
  let a : ℕ → ℝ := fun n => M / ((n : ℝ) + 3)
  let u : ℕ → ℝ := fun n => M - M / ((n : ℝ) + 3)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => div_pos hS.M_pos (by positivity)
  have hau : ∀ n : ℕ, a n ≤ u n := by
    intro n
    dsimp [a, u]
    have hden : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : M / ((n : ℝ) + 3) ≤ M / 3 :=
      div_le_div_of_nonneg_left hS.M_pos.le (by norm_num) hden
    linarith [hS.M_pos]
  have hu_lt : ∀ n : ℕ, u n < M := fun n => sub_lt_self M (ha_pos n)
  have hae_n : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Ioo (a n) (u n) → DifferentiableAt ℝ V t := by
    intro n
    have hm_n : MonotoneOn V (Icc (a n) (u n)) :=
      hS.monotoneOn_neg_log.mono fun t ht =>
        ⟨(ha_pos n).le.trans ht.1, ht.2.trans_lt (hu_lt n)⟩
    filter_upwards [hm_n.ae_differentiableWithinAt_of_mem] with t ht hmem
    exact (ht (Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)
  filter_upwards [ae_all_iff.mpr hae_n] with t ht_all ht
  let δ := min t (M - t)
  have hδ : 0 < δ := lt_min ht.1 (sub_pos.mpr ht.2)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / δ)
  have han_lt : a n < δ := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : M < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    nlinarith [hδ]
  have hmem_n : t ∈ Ioo (a n) (u n) :=
    ⟨han_lt.trans_le (min_le_left _ _),
      by linarith [han_lt.trans_le (min_le_right t (M - t))]⟩
  have hdiff : DifferentiableAt ℝ V t := ht_all n hmem_n
  have hright := (hS.hasDerivWithinAt_hazard ⟨ht.1.le, ht.2⟩).1
  have heq_p : deriv V t = hazard S t :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ioi t))
  have hVd : HasDerivAt V (hazard S t) t := heq_p ▸ hdiff.hasDerivAt
  have hS_loc : S =ᶠ[𝓝 t] fun w => Real.exp (-V w) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
    dsimp [V]
    rw [neg_neg, Real.exp_log (hS.pos_Ico w ⟨hw.1.le, hw.2⟩)]
  have hSd : HasDerivAt S (-hazard S t * S t) t := by
    have hexp : HasDerivAt (fun w => Real.exp (-V w)) (Real.exp (-V t) * (-hazard S t)) t :=
      hVd.neg.exp
    have hval : Real.exp (-V t) * (-hazard S t) = -hazard S t * S t := by
      dsimp [V]
      rw [neg_neg, Real.exp_log (hS.pos_Ico t ⟨ht.1.le, ht.2⟩), mul_comm]
    exact (hval ▸ hexp).congr_of_eventuallyEq hS_loc
  exact ⟨hVd, hSd⟩

theorem aestronglyMeasurable_hazard (hS : SurvivalProfile S M) :
    AEStronglyMeasurable (hazard S) (volume.restrict (Ioo 0 M)) := by
  let V := fun u => -Real.log (S u)
  refine (aestronglyMeasurable_deriv V _).congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hS.ae_hasDerivAt_neg_log_and_survival] with t ht hmem
  exact (ht hmem).1.deriv

theorem aemeasurable_hazard (hS : SurvivalProfile S M) :
    AEMeasurable (hazard S) (volume.restrict (Ioo 0 M)) :=
  hS.aestronglyMeasurable_hazard.aemeasurable

/-- Supporting tangent line inequality `V(t) + p(t)(u - t) ≤ V(u)` on `[0, M)`. -/
theorem tangent_neg_log (hS : SurvivalProfile S M) {t u : ℝ}
    (ht : t ∈ Ico 0 M) (hu : u ∈ Ico t M) :
    -Real.log (S t) + hazard S t * (u - t) ≤ -Real.log (S u) := by
  rcases eq_or_lt_of_le hu.1 with rfl | htu
  · simp
  have hsec := (hS.hasDerivWithinAt_hazard ht).2.2 u ⟨htu, hu.2⟩
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htu)] at hsec
  linarith

/-- Exponential survival comparison `S(u) ≤ S(t) exp(-p(t)(u - t))` for `t ≤ u < M`. -/
theorem survival_le_mul_exp_hazard (hS : SurvivalProfile S M) {t u : ℝ}
    (ht : t ∈ Ico 0 M) (hu : u ∈ Ico t M) :
    S u ≤ S t * Real.exp (-hazard S t * (u - t)) := by
  have hu0 : u ∈ Ico 0 M := ⟨ht.1.trans hu.1, hu.2⟩
  have htan := hS.tangent_neg_log ht hu
  have hlog : Real.log (S u) ≤ Real.log (S t) + (-hazard S t * (u - t)) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (hS.pos_Ico u hu0), Real.exp_add, Real.exp_log (hS.pos_Ico t ht)] at hexp

/-- Exact exponential integral `∫_t^M exp(-p (u - t)) du = (1 - exp(-(M - t) p)) / p` for `p ≠ 0`. -/
theorem integral_exp_neg_mul_sub {t M p : ℝ} (hp : p ≠ 0) :
    (∫ u in t..M, Real.exp (-p * (u - t))) = (1 - Real.exp (-(M - t) * p)) / p := by
  let F : ℝ → ℝ := fun u => -Real.exp (-p * (u - t)) / p
  have hderiv : ∀ u ∈ uIcc t M, HasDerivAt F (Real.exp (-p * (u - t))) u := by
    intro u _
    have h1 : HasDerivAt (fun w : ℝ => -p * (w - t)) (-p) u := by
      simpa using ((hasDerivAt_id u).sub_const t).const_mul (-p)
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-p * (w - t)))
        (Real.exp (-p * (u - t)) * (-p)) u := h1.exp
    convert (h2.neg.div_const p) using 1
    field_simp
  have hint : IntervalIntegrable (fun u => Real.exp (-p * (u - t))) volume t M :=
    (Continuous.intervalIntegrable (by fun_prop) t M)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have h0 : -p * (t - t) = 0 := by ring
  have h1 : -p * (M - t) = -(M - t) * p := by ring
  rw [h0, h1, Real.exp_zero]
  ring

/-- Tangent bound `G(t) p(t) ≤ S(t) (1 - exp(-(M - t) p(t)))` for `t ∈ [0, M)`.
Notice this holds for `p(t) = 0` as well (both sides vanish). -/
theorem residual_mul_hazard_le_one_sub_exp (hS : SurvivalProfile S M) {t : ℝ}
    (ht : t ∈ Ico 0 M) :
    residual S M t * hazard S t ≤ S t * (1 - Real.exp (-(M - t) * hazard S t)) := by
  have hp0 : 0 ≤ hazard S t := hS.hazard_nonneg ht
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · simp [← hp_zero]
  have hle_int : residual S M t ≤ ∫ u in t..M, S t * Real.exp (-hazard S t * (u - t)) := by
    dsimp [residual]
    rw [intervalIntegral.integral_of_le ht.2.le, intervalIntegral.integral_of_le ht.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((hS.integrableOn_survival_Icc ht.1 ht.2.le).mono_set Ioo_subset_Icc_self)
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun u hu => ?_
    exact hS.survival_le_mul_exp_hazard ht ⟨hu.1.le, hu.2⟩
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub hp_pos.ne'] at hle_int
  have hmul := mul_le_mul_of_nonneg_right hle_int hp_pos.le
  rwa [mul_div_assoc', div_mul_cancel₀ _ hp_pos.ne'] at hmul

/-- Tangent bound `G(t) p(t) ≤ S(t)` on `[0, M)`. -/
theorem residual_mul_hazard_le_survival (hS : SurvivalProfile S M) {t : ℝ}
    (ht : t ∈ Ico 0 M) :
    residual S M t * hazard S t ≤ S t := by
  refine (hS.residual_mul_hazard_le_one_sub_exp ht).trans ?_
  have hpos : 0 ≤ Real.exp (-(M - t) * hazard S t) := (Real.exp_pos _).le
  exact mul_le_of_le_one_right (hS.pos_Ico t ht).le (by linarith)

/-- Strict positivity and upper bound `0 < 1 - r(t) p(t) ≤ 1` for `r = G / S` on `[0, M)`. -/
theorem one_sub_residual_div_mul_hazard_bounds (hS : SurvivalProfile S M) {t : ℝ}
    (ht : t ∈ Ico 0 M) :
    Real.exp (-(M - t) * hazard S t) ≤ 1 - residual S M t / S t * hazard S t ∧
      0 < 1 - residual S M t / S t * hazard S t ∧
      1 - residual S M t / S t * hazard S t ≤ 1 := by
  have hSt : 0 < S t := hS.pos_Ico t ht
  have htan : residual S M t / S t * hazard S t ≤ 1 - Real.exp (-(M - t) * hazard S t) := by
    have h : residual S M t * hazard S t / S t ≤ 1 - Real.exp (-(M - t) * hazard S t) := by
      rw [div_le_iff₀ hSt, mul_comm (1 - _)]
      exact hS.residual_mul_hazard_le_one_sub_exp ht
    rwa [mul_div_right_comm] at h
  have hlow : Real.exp (-(M - t) * hazard S t) ≤ 1 - residual S M t / S t * hazard S t := by
    linarith
  have hnonneg : 0 ≤ residual S M t / S t * hazard S t :=
    mul_nonneg (div_nonneg (hS.residual_nonneg ht.1 ht.2.le) hSt.le) (hS.hazard_nonneg ht)
  exact ⟨hlow, (Real.exp_pos _).trans_le hlow, by linarith⟩

/-- Submultiplicative global bound `∫_0^M √S(t) dt ≤ 2` when `∫_0^M S(t) dt ≤ 1`. -/
theorem integral_sqrt_le_two (hS : SurvivalProfile S M)
    (hnorm : ∫ t in (0 : ℝ)..M, S t ≤ 1) :
    ∫ t in (0 : ℝ)..M, Real.sqrt (S t) ≤ 2 := by
  calc
    ∫ t in (0 : ℝ)..M, Real.sqrt (S t) ≤ ∫ t in (0 : ℝ)..M, S (t / 2) := by
      refine intervalIntegral.integral_mono_on hS.M_pos.le
        (hS.intervalIntegrable_sqrt_survival le_rfl hS.M_pos.le) ?_ fun t ht =>
          hS.sqrt_le_half ht.1
      have hanti : AntitoneOn (fun t => S (t / 2)) (uIcc 0 M) := by
        intro x hx y hy hxy
        rw [uIcc_of_le hS.M_pos.le] at hx hy
        exact hS.antitone (show (0 : ℝ) ≤ x / 2 by linarith [hx.1])
          (show (0 : ℝ) ≤ y / 2 by linarith [hy.1]) (by linarith)
      exact hanti.intervalIntegrable
    _ = 2 * ∫ u in (0 : ℝ)..(M / 2), S u := by
      have hdiv := intervalIntegral.inv_smul_integral_comp_div S (2 : ℝ) (a := 0) (b := M)
      rw [zero_div, smul_eq_mul] at hdiv
      linarith
    _ ≤ 2 * ∫ u in (0 : ℝ)..M, S u := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hhalf : 0 ≤ M / 2 := by linarith [hS.M_pos]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hS.intervalIntegrable_survival le_rfl hhalf)
        (hS.intervalIntegrable_survival hhalf hS.M_pos.le)
      have hrem : 0 ≤ ∫ u in (M / 2)..M, S u :=
        intervalIntegral.integral_nonneg (by linarith [hS.M_pos]) fun u hu =>
          hS.nonneg u (hhalf.trans hu.1)
      linarith
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = 2 := mul_one 2

/-- Submultiplicative tail integral bound:
`∫_T^M √S(t) dt ≤ e^{-L/2} ∫_0^M √S(t) dt` whenever `0 ≤ T ≤ M` and `(T < M → S T ≤ e^{-L})`. -/
theorem integral_tail_sqrt_le_exp_mul (hS : SurvivalProfile S M) {T L : ℝ}
    (hT0 : 0 ≤ T) (hTM : T ≤ M) (hST : T < M → S T ≤ Real.exp (-L)) :
    ∫ t in T..M, Real.sqrt (S t) ≤ Real.exp (-L / 2) * ∫ t in (0 : ℝ)..M, Real.sqrt (S t) := by
  rcases eq_or_lt_of_le hTM with rfl | hlt
  · rw [intervalIntegral.integral_same]
    exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hS.M_pos.le fun _ _ => Real.sqrt_nonneg _)
  have hST' : S T ≤ Real.exp (-L) := hST hlt
  have hexp_sqrt : Real.sqrt (Real.exp (-L)) = Real.exp (-L / 2) := by
    have hsq : Real.exp (-L) = Real.exp (-L / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hint_shift : IntervalIntegrable (fun t => Real.sqrt (S (t - T))) volume T M := by
    have hanti : AntitoneOn (fun t => Real.sqrt (S (t - T))) (uIcc T M) := by
      intro x hx y hy hxy
      rw [uIcc_of_le hlt.le] at hx hy
      exact Real.sqrt_le_sqrt
        (hS.antitone (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1) (by linarith))
    exact hanti.intervalIntegrable
  calc
    ∫ t in T..M, Real.sqrt (S t)
      ≤ ∫ t in T..M, Real.exp (-L / 2) * Real.sqrt (S (t - T)) := by
        refine intervalIntegral.integral_mono_on hlt.le
          (hS.intervalIntegrable_sqrt_survival hT0 hS.M_pos.le)
          (hint_shift.const_mul (Real.exp (-L / 2))) fun t ht => ?_
        have hsub0 : 0 ≤ t - T := sub_nonneg.mpr ht.1
        have hsm : S t ≤ Real.exp (-L) * S (t - T) := by
          calc
            S t = S (T + (t - T)) := by ring_nf
            _ ≤ S T * S (t - T) := hS.submult hT0 hsub0
            _ ≤ Real.exp (-L) * S (t - T) :=
              mul_le_mul_of_nonneg_right hST' (hS.nonneg _ hsub0)
        calc
          Real.sqrt (S t) ≤ Real.sqrt (Real.exp (-L) * S (t - T)) := Real.sqrt_le_sqrt hsm
          _ = Real.sqrt (Real.exp (-L)) * Real.sqrt (S (t - T)) :=
            Real.sqrt_mul (Real.exp_pos _).le _
          _ = Real.exp (-L / 2) * Real.sqrt (S (t - T)) := by rw [hexp_sqrt]
    _ = Real.exp (-L / 2) * ∫ u in (0 : ℝ)..(M - T), Real.sqrt (S u) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u => Real.sqrt (S u)) T, sub_self]
    _ ≤ Real.exp (-L / 2) * ∫ u in (0 : ℝ)..M, Real.sqrt (S u) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hsub0 : 0 ≤ M - T := sub_nonneg.mpr hlt.le
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hS.intervalIntegrable_sqrt_survival le_rfl hsub0)
          (hS.intervalIntegrable_sqrt_survival hsub0 hS.M_pos.le)
        have hrem : 0 ≤ ∫ u in (M - T)..M, Real.sqrt (S u) :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
        linarith

/-- Combined submultiplicative tail bound `∫_T^M √S(t) dt ≤ 2 e^{-L/2}`. -/
theorem integral_tail_sqrt_le_two_exp (hS : SurvivalProfile S M)
    (hnorm : ∫ t in (0 : ℝ)..M, S t ≤ 1) {T L : ℝ}
    (hT0 : 0 ≤ T) (hTM : T ≤ M) (hST : T < M → S T ≤ Real.exp (-L)) :
    ∫ t in T..M, Real.sqrt (S t) ≤ 2 * Real.exp (-L / 2) := by
  calc
    ∫ t in T..M, Real.sqrt (S t)
      ≤ Real.exp (-L / 2) * ∫ t in (0 : ℝ)..M, Real.sqrt (S t) :=
        hS.integral_tail_sqrt_le_exp_mul hT0 hTM hST
    _ ≤ Real.exp (-L / 2) * 2 :=
        mul_le_mul_of_nonneg_left (hS.integral_sqrt_le_two hnorm) (Real.exp_pos _).le
    _ = 2 * Real.exp (-L / 2) := mul_comm _ _

/-- Specialization to the truncation endpoint `T = cutoff S M L` for `L > 0`. -/
theorem integral_cutoff_tail_sqrt_le (hS : SurvivalProfile S M)
    (hnorm : ∫ t in (0 : ℝ)..M, S t ≤ 1) {L : ℝ} (hL : 0 < L) :
    ∫ t in (hS.cutoff L)..M, Real.sqrt (S t) ≤
      Real.exp (-L / 2) * ∫ t in (0 : ℝ)..M, Real.sqrt (S t) ∧
    ∫ t in (hS.cutoff L)..M, Real.sqrt (S t) ≤ 2 * Real.exp (-L / 2) := by
  have hT0 : 0 ≤ hS.cutoff L := (hS.cutoff_pos hL).le
  have hTM : hS.cutoff L ≤ M := hS.cutoff_le hL.le
  have hST : hS.cutoff L < M → S (hS.cutoff L) ≤ Real.exp (-L) :=
    fun h => (hS.survival_cutoff_eq hL h).2.le
  exact ⟨hS.integral_tail_sqrt_le_exp_mul hT0 hTM hST,
    hS.integral_tail_sqrt_le_two_exp hnorm hT0 hTM hST⟩

/-- Tail integral bound for `-∫_T^M S(t) m(t) dt` from `|S(t) m(t)| ≤ √S(t)`. -/
theorem neg_integral_tail_mul_le (hS : SurvivalProfile S M)
    (hnorm : ∫ t in (0 : ℝ)..M, S t ≤ 1) {m : ℝ → ℝ} {T L : ℝ}
    (hT0 : 0 ≤ T) (hTM : T ≤ M) (hST : T < M → S T ≤ Real.exp (-L))
    (hint : IntervalIntegrable (fun t => S t * m t) volume T M)
    (hcs : ∀ᵐ t ∂volume, t ∈ Ioo T M → |S t * m t| ≤ Real.sqrt (S t)) :
    -∫ t in T..M, S t * m t ≤ 2 * Real.exp (-L / 2) := by
  have habs_le : -∫ t in T..M, S t * m t ≤ ∫ t in T..M, |S t * m t| := by
    calc
      -∫ t in T..M, S t * m t ≤ |∫ t in T..M, S t * m t| := neg_le_abs _
      _ ≤ ∫ t in T..M, |S t * m t| := intervalIntegral.abs_integral_le_integral_abs hTM
  have hsqrt_le : ∫ t in T..M, |S t * m t| ≤ ∫ t in T..M, Real.sqrt (S t) := by
    rw [intervalIntegral.integral_of_le hTM, intervalIntegral.integral_of_le hTM,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hi_abs : IntegrableOn (fun t => |S t * m t|) (Ioo T M) volume :=
      hint.abs.1.mono_set Ioo_subset_Ioc_self
    have hi_sqrt : IntegrableOn (fun t => Real.sqrt (S t)) (Ioo T M) volume :=
      (hS.intervalIntegrable_sqrt_survival hT0 hS.M_pos.le).1.mono_set Ioo_subset_Ioc_self
    refine setIntegral_mono_ae_restrict hi_abs hi_sqrt ?_
    exact (ae_restrict_iff' measurableSet_Ioo).mpr hcs
  exact habs_le.trans (hsqrt_le.trans (hS.integral_tail_sqrt_le_two_exp hnorm hT0 hTM hST))

end SurvivalProfile

/-! ## Exhaustion and the bulk integral inequality -/

section Bulk

/-- Exhaustion on `(0, T)`: if a nonnegative a.e. strongly measurable function `g` is
integrable on every compact interior subinterval `[a, u] ⊂ (0, T)` with integral at most `K`,
then `g` is integrable on `(0, T)` (and `0..T`) with `∫_0^T g ≤ K`. -/
theorem exhaustion_integral_le {g : ℝ → ℝ} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hnonneg : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → 0 ≤ g t)
    (hsub : ∀ a u, 0 < a → a ≤ u → u < T →
      IntervalIntegrable g volume a u ∧ ∫ t in a..u, g t ≤ K) :
    IntegrableOn g (Ioo 0 T) volume ∧ IntervalIntegrable g volume 0 T ∧
      (∫ t in (0 : ℝ)..T, g t) ≤ K := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨by simp, IntervalIntegrable.refl, ?_⟩
    rw [intervalIntegral.integral_same]
    exact hK
  let a : ℕ → ℝ := fun n => T / ((n : ℝ) + 3)
  let u : ℕ → ℝ := fun n => T - T / ((n : ℝ) + 3)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => div_pos hT_pos (by positivity)
  have hau : ∀ n : ℕ, a n ≤ u n := by
    intro n
    dsimp [a, u]
    have hden : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : T / ((n : ℝ) + 3) ≤ T / 3 :=
      div_le_div_of_nonneg_left hT_pos.le (by norm_num) hden
    linarith
  have hu_lt : ∀ n : ℕ, u n < T := fun n => sub_lt_self T (ha_pos n)
  have ha_anti : Antitone a := by
    intro m n hmn
    dsimp [a]
    exact div_le_div_of_nonneg_left hT_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 3)
  have hu_mono : Monotone u := by
    intro m n hmn
    exact sub_le_sub_left (ha_anti hmn) T
  let E : ℕ → Set ℝ := fun n => Ioc (a n) (u n)
  have hE_mono : Monotone E := fun m n hmn t ht =>
    ⟨(ha_anti hmn).trans_lt ht.1, ht.2.trans (hu_mono hmn)⟩
  have hE_sub : ∀ n, E n ⊆ Ioo 0 T := fun n t ht =>
    ⟨(ha_pos n).trans ht.1, ht.2.trans_lt (hu_lt n)⟩
  have hE_iUnion : (⋃ n : ℕ, E n) = Ioo 0 T := by
    ext t
    simp only [mem_iUnion, E, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, hn1, hn2⟩
      exact ⟨(ha_pos n).trans hn1, hn2.trans_lt (hu_lt n)⟩
    · rintro ⟨ht0, htT⟩
      let δ := min t (T - t)
      have hδ : 0 < δ := lt_min ht0 (sub_pos.mpr htT)
      obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
      have hden_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have han_lt : a n < δ := by
        dsimp [a]
        rw [div_lt_iff₀ hden_pos]
        have h1 : T < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
        nlinarith [hδ]
      exact ⟨n, han_lt.trans_le (min_le_left _ _),
        by linarith [han_lt.trans_le (min_le_right t (T - t))]⟩
  have hgnn_restrict : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] g :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hnonneg
  have hlint_n : ∀ n : ℕ,
      ∫⁻ t in E n, ENNReal.ofReal (g t) ≤ ENNReal.ofReal K := by
    intro n
    obtain ⟨hint_n, hle_n⟩ := hsub (a n) (u n) (ha_pos n) (hau n) (hu_lt n)
    have hint_E : IntegrableOn g (E n) volume := hint_n.1
    have hnn_E : 0 ≤ᵐ[volume.restrict (E n)] g :=
      ae_restrict_of_ae_restrict_of_subset (hE_sub n) hgnn_restrict
    rw [← ofReal_integral_eq_lintegral_ofReal hint_E hnn_E,
      ← intervalIntegral.integral_of_le (hau n)]
    exact ENNReal.ofReal_le_ofReal hle_n
  have hlint : ∫⁻ t in Ioo 0 T, ENNReal.ofReal (g t) ≤ ENNReal.ofReal K := by
    rw [← hE_iUnion, setLIntegral_iUnion_of_directed _ hE_mono.directed_le]
    exact iSup_le hlint_n
  have hfin : HasFiniteIntegral g (volume.restrict (Ioo 0 T)) := by
    rw [HasFiniteIntegral]
    have heq : ∫⁻ t in Ioo 0 T, ‖g t‖ₑ = ∫⁻ t in Ioo 0 T, ENNReal.ofReal (g t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgnn_restrict] with t ht
      rw [Real.eNorm_eq_ofReal ht]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint_Ioo : IntegrableOn g (Ioo 0 T) volume := ⟨hmeas, hfin⟩
  have hint_int : IntervalIntegrable g volume 0 T := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le]
  refine ⟨hint_Ioo, hint_int, ?_⟩
  rw [intervalIntegral.integral_of_le hT_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hgnn_restrict hmeas]
  calc
    (∫⁻ t in Ioo 0 T, ENNReal.ofReal (g t)).toReal
      ≤ (ENNReal.ofReal K).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = K := ENNReal.toReal_ofReal hK

/-- First step of the bulk inequality:
integrating by parts on compact interior subintervals `[a, u] ⊂ (0, T)` and passing to the
limits `a → 0+` (using `m(0+) = 0`) and `u → T-` yields
`-∫_0^T S(t) m(t) dt ≤ ∫_0^T G(t) (-m'(t))_+ dt`. -/
theorem neg_integral_bulk_le_posPart_deriv {S G m : ℝ → ℝ} {T M : ℝ}
    (hT : 0 ≤ T) (hTM : T ≤ M)
    (hS0 : ∀ t ∈ Ioo 0 M, 0 ≤ S t)
    (hS_int : IntervalIntegrable S volume 0 M)
    (hG0 : ∀ t ∈ Ioo 0 T, 0 ≤ G t)
    (hG : ∀ t ∈ Ioo 0 T, ∫ w in t..M, S w ≤ G t)
    (hSm_int : IntervalIntegrable (fun t => S t * m t) volume 0 T)
    (hm0 : Tendsto m (𝓝[>] 0) (𝓝 0))
    (hm_ac : ∀ a u, 0 < a → a ≤ u → u < T → AbsolutelyContinuousOnInterval m a u)
    (hGm'_int : IntervalIntegrable (fun t => G t * max (-deriv m t) 0) volume 0 T) :
    -∫ t in (0 : ℝ)..T, S t * m t ≤ ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  have hM_pos : 0 < M := lt_of_lt_of_le hT_pos hTM
  have hS_Ioo : IntegrableOn S (Ioo 0 M) volume :=
    hS_int.1.mono_set Ioo_subset_Ioc_self
  have hGm'_Ioo : IntegrableOn (fun t => G t * max (-deriv m t) 0) (Ioo 0 T) volume :=
    hGm'_int.1.mono_set Ioo_subset_Ioc_self
  -- Interior estimate on `[a, u] ⊂ (0, T)`
  have h_sub : ∀ a u, 0 < a → a ≤ u → u < T →
      -∫ t in a..u, S t * m t ≤
        (∫ w in (0 : ℝ)..M, S w) * |m a| + ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 := by
    intro a u ha hau huT
    have huM : u < M := huT.trans_le hTM
    have hSu : IntervalIntegrable S volume a u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hau]
      exact hS_Ioo.mono_set fun t ht => ⟨ha.trans ht.1, ht.2.trans_lt huM⟩
    let Hu : ℝ → ℝ := fun t => -∫ w in u..t, S w
    have hHu_eq : ∀ t, Hu t = ∫ w in t..u, S w := fun t => by
      dsimp [Hu]
      exact (intervalIntegral.integral_symm u t).symm
    have hHu_u : Hu u = 0 := by simp [Hu]
    have hHu_ac : AbsolutelyContinuousOnInterval Hu a u :=
      (hSu.absolutelyContinuousOnInterval_intervalIntegral (c := u) right_mem_uIcc).neg
    have hma_ac : AbsolutelyContinuousOnInterval m a u := hm_ac a u ha hau huT
    have hibp := hHu_ac.integral_mul_deriv_eq_deriv_mul hma_ac
    have hderiv_Hu : ∫ t in a..u, deriv Hu t * m t = -∫ t in a..u, S t * m t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hSu.ae_hasDerivAt_integral] with t ht hmem
      have ht_uIcc : t ∈ uIcc a u := uIoc_subset_uIcc hmem
      have hd : HasDerivAt Hu (-S t) t := (ht ht_uIcc u right_mem_uIcc).neg
      rw [hd.deriv]
      ring
    rw [hHu_u, zero_mul, zero_sub, hderiv_Hu, sub_neg_eq_add] at hibp
    have heq_int : -∫ t in a..u, S t * m t =
        -Hu a * m a + ∫ t in a..u, Hu t * (-deriv m t) := by
      have hneg : ∫ t in a..u, Hu t * (-deriv m t) = -∫ t in a..u, Hu t * deriv m t := by
        simp_rw [mul_neg, intervalIntegral.integral_neg]
      linarith
    have hHu_bounds : ∀ t ∈ Icc a u, 0 ≤ Hu t ∧ Hu t ≤ G t := by
      intro t ht
      rw [hHu_eq]
      have ht_Ioo : t ∈ Ioo 0 T := ⟨lt_of_lt_of_le ha ht.1, ht.2.trans_lt huT⟩
      have h0 : 0 ≤ ∫ w in t..u, S w := by
        rw [intervalIntegral.integral_of_le ht.2, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_nonneg measurableSet_Ioo fun w hw =>
          hS0 w ⟨ha.trans (ht.1.trans_lt hw.1), hw.2.trans huM⟩
      have hsplit : (∫ w in t..u, S w) + (∫ w in u..M, S w) = ∫ w in t..M, S w := by
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine hS_int.mono_set ?_
          rw [uIcc_of_le ht.2, uIcc_of_le hM_pos.le]
          exact Icc_subset_Icc (ha.le.trans ht.1) huM.le
        · refine hS_int.mono_set ?_
          rw [uIcc_of_le huM.le, uIcc_of_le hM_pos.le]
          exact Icc_subset_Icc (ha.le.trans hau) le_rfl
      have hrem0 : 0 ≤ ∫ w in u..M, S w := by
        rw [intervalIntegral.integral_of_le huM.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_nonneg measurableSet_Ioo fun w hw =>
          hS0 w ⟨ha.trans (hau.trans_lt hw.1), hw.2⟩
      exact ⟨h0, (by linarith : ∫ w in t..u, S w ≤ ∫ w in t..M, S w).trans (hG t ht_Ioo)⟩
    have hHua_le : Hu a ≤ ∫ w in (0 : ℝ)..M, S w := by
      rw [hHu_eq, intervalIntegral.integral_of_le hau, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hM_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set hS_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hS0)) ?_
      exact Eventually.of_forall fun w hw => ⟨ha.trans hw.1, hw.2.trans huM⟩
    have hS0M_nonneg : 0 ≤ ∫ w in (0 : ℝ)..M, S w := by
      rw [intervalIntegral.integral_of_le hM_pos.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo hS0
    have hbd_term : -Hu a * m a ≤ (∫ w in (0 : ℝ)..M, S w) * |m a| := by
      have hHua0 : 0 ≤ Hu a := (hHu_bounds a ⟨le_rfl, hau⟩).1
      calc
        -Hu a * m a = -(Hu a * m a) := neg_mul _ _
        _ ≤ |-(Hu a * m a)| := le_abs_self _
        _ = Hu a * |m a| := by rw [abs_neg, abs_mul, abs_of_nonneg hHua0]
        _ ≤ (∫ w in (0 : ℝ)..M, S w) * |m a| :=
            mul_le_mul_of_nonneg_right hHua_le (abs_nonneg _)
    have hint_term : ∫ t in a..u, Hu t * (-deriv m t) ≤
        ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 := by
      have h1 : ∫ t in a..u, Hu t * (-deriv m t) ≤
          ∫ t in a..u, G t * max (-deriv m t) 0 := by
        have hi_left : IntervalIntegrable (fun t => Hu t * (-deriv m t)) volume a u :=
          (hma_ac.intervalIntegrable_deriv.neg).continuousOn_mul hHu_ac.continuousOn
        have hi_right : IntervalIntegrable (fun t => G t * max (-deriv m t) 0) volume a u := by
          refine hGm'_int.mono_set ?_
          rw [uIcc_of_le hau, uIcc_of_le hT_pos.le]
          exact Icc_subset_Icc ha.le huT.le
        exact intervalIntegral.integral_mono_on hau hi_left hi_right fun t ht => by
          obtain ⟨hH0, hHG⟩ := hHu_bounds t ht
          calc
            Hu t * (-deriv m t) ≤ Hu t * max (-deriv m t) 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hH0
            _ ≤ G t * max (-deriv m t) 0 :=
              mul_le_mul_of_nonneg_right hHG (le_max_right _ _)
      have h2 : ∫ t in a..u, G t * max (-deriv m t) 0 ≤
          ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 := by
        rw [intervalIntegral.integral_of_le hau, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hT_pos.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_set hGm'_Ioo
          ((ae_restrict_iff' measurableSet_Ioo).mpr
            (Eventually.of_forall fun t ht =>
              mul_nonneg (hG0 t ht) (le_max_right _ _))) ?_
        exact Eventually.of_forall fun t ht => ⟨ha.trans ht.1, ht.2.trans huT⟩
      exact h1.trans h2
    linarith [heq_int, hbd_term, hint_term]
  -- Pass to the limits `a → 0+` and `u → T-` via continuity of `x ↦ ∫_0^x S m`
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, S t * m t
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hac := hSm_int.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) left_mem_uIcc
    simpa [uIcc_of_le hT_pos.le] using hac.continuousOn
  have h_u : ∀ u ∈ Ioo 0 T,
      -F u ≤ ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 := by
    intro u hu
    have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc0 : ContinuousWithinAt F (Icc 0 T) 0 := hF_cont 0 ⟨le_rfl, hT_pos.le⟩
      have hc0' : ContinuousWithinAt F (Ioi 0) 0 :=
        hc0.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hT_pos) Ioo_subset_Icc_self)
      simpa [F] using hc0'.tendsto
    have h_lhs : Tendsto (fun a => -(F u - F a)) (𝓝[>] (0 : ℝ)) (𝓝 (-F u)) := by
      simpa using (tendsto_const_nhds.sub hF0).neg
    have h_rhs : Tendsto
        (fun a => (∫ w in (0 : ℝ)..M, S w) * |m a| +
          ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0)) := by
      have hm_abs : Tendsto (fun a => |m a|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hm0.abs
      simpa using (tendsto_const_nhds.mul hm_abs).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT hu.1] with a ha
    have hsplit_a : F a + (∫ t in a..u, S t * m t) = F u := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine hSm_int.mono_set ?_
        rw [uIcc_of_le ha.1.le, uIcc_of_le hT_pos.le]
        exact Icc_subset_Icc le_rfl (ha.2.trans hu.2).le
      · refine hSm_int.mono_set ?_
        rw [uIcc_of_le ha.2.le, uIcc_of_le hT_pos.le]
        exact Icc_subset_Icc ha.1.le hu.2.le
    have heq_au : -(F u - F a) = -∫ t in a..u, S t * m t := by linarith
    rw [heq_au]
    exact h_sub a u ha.1 ha.2.le hu.2
  have hFT : Tendsto (fun u => -F u) (𝓝[<] T) (𝓝 (-F T)) := by
    have hcT : ContinuousWithinAt F (Icc 0 T) T := hF_cont T ⟨hT_pos.le, le_rfl⟩
    have hcT' : ContinuousWithinAt F (Iio T) T :=
      hcT.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos) Ioo_subset_Icc_self)
    exact hcT'.tendsto.neg
  refine le_of_tendsto hFT ?_
  filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu
  exact h_u u hu

/-- Second step of the bulk inequality:
from `G p ≤ S`, `tr C_t ≤ h + c_L √h`, `v ≥ speed (G/S) m' (2 p tr C_t / (h b))`,
`∫_0^T S ≤ 1`, and `∫_0^T S v ≤ K`, we deduce both integrability of `G (-m')_+` on `(0, T)`
and `∫_0^T G (-m')_+ ≤ K + 2(1 + c_L / √h) / b`. -/
theorem integral_residual_mul_posPart_le {S G p m trC v : ℝ → ℝ}
    {T h b c K : ℝ}
    (hT : 0 ≤ T) (hh : 0 < h) (hb : 0 < b) (hc : 0 ≤ c)
    (hS_pos : ∀ t ∈ Ioo 0 T, 0 < S t)
    (hG0 : ∀ t ∈ Ioo 0 T, 0 ≤ G t)
    (hp0 : ∀ t ∈ Ioo 0 T, 0 ≤ p t)
    (hGp : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → G t * p t ≤ S t)
    (htr : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → trC t ≤ h + c * Real.sqrt h)
    (hv : ∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      speed (G t / S t) (deriv m t) (2 * p t * trC t / (h * b)) ≤ v t)
    (hS_int : IntervalIntegrable S volume 0 T)
    (hS_le1 : ∫ t in (0 : ℝ)..T, S t ≤ 1)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Ioo 0 T)))
    (hSv_int : IntervalIntegrable (fun t => S t * v t) volume 0 T)
    (hSv_le : ∫ t in (0 : ℝ)..T, S t * v t ≤ K) :
    IntervalIntegrable (fun t => G t * max (-deriv m t) 0) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 ≤
        K + 2 * (1 + c / Real.sqrt h) / b := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨IntervalIntegrable.refl, ?_⟩
    rw [intervalIntegral.integral_same] at hSv_le ⊢
    have hadd : 0 ≤ 2 * (1 + c / Real.sqrt h) / b := by positivity
    linarith
  have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let α : ℝ := 2 * (1 + c / Real.sqrt h) / b
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      G t * max (-deriv m t) 0 ≤ S t * v t + α * S t := by
    filter_upwards [hGp, htr, hv] with t hGp_t htr_t hv_t ht
    have hSt : 0 < S t := hS_pos t ht
    have hGt : 0 ≤ G t := hG0 t ht
    have hpt : 0 ≤ p t := hp0 t ht
    have hshift_le : 2 * p t * trC t / (h * b) ≤ α * p t := by
      have h1 : 2 * p t * trC t ≤ 2 * p t * (h + c * Real.sqrt h) :=
        mul_le_mul_of_nonneg_left (htr_t ht) (by positivity)
      have h2 : 2 * p t * trC t / (h * b) ≤ 2 * p t * (h + c * Real.sqrt h) / (h * b) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have heq : 2 * p t * (h + c * Real.sqrt h) / (h * b) = α * p t := by
        dsimp [α]
        have h_eq_sq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
        field_simp
        calc
          p t * Real.sqrt h * (h + c * Real.sqrt h)
            = p t * (Real.sqrt h * h + c * (Real.sqrt h * Real.sqrt h)) := by ring
          _ = p t * h * (Real.sqrt h + c) := by rw [h_eq_sq]; ring
      exact h2.trans_eq heq
    have hmax : max (-deriv m t) 0 ≤
        max (-deriv m t - 2 * p t * trC t / (h * b)) 0 + α * p t := by
      have hαp : 0 ≤ α * p t := mul_nonneg hα0 hpt
      refine max_le ?_ (le_add_of_nonneg_of_le (le_max_right _ _) hαp)
      have hle1 : -deriv m t - 2 * p t * trC t / (h * b) ≤
          max (-deriv m t - 2 * p t * trC t / (h * b)) 0 := le_max_left _ _
      linarith
    have hG_speed : G t * max (-deriv m t - 2 * p t * trC t / (h * b)) 0 ≤ S t * v t := by
      have hv' := mul_le_mul_of_nonneg_left (hv_t ht) hSt.le
      dsimp [speed] at hv'
      rwa [← mul_assoc, mul_div_cancel₀ _ hSt.ne'] at hv'
    calc
      G t * max (-deriv m t) 0
        ≤ G t * (max (-deriv m t - 2 * p t * trC t / (h * b)) 0 + α * p t) :=
          mul_le_mul_of_nonneg_left hmax hGt
      _ = G t * max (-deriv m t - 2 * p t * trC t / (h * b)) 0 + α * (G t * p t) := by ring
      _ ≤ S t * v t + α * S t :=
          add_le_add hG_speed (mul_le_mul_of_nonneg_left (hGp_t ht) hα0)
  have hdom_Ioo : IntegrableOn (fun t => S t * v t + α * S t) (Ioo 0 T) volume :=
    (hSv_int.1.mono_set Ioo_subset_Ioc_self).add
      ((hS_int.1.mono_set Ioo_subset_Ioc_self).const_mul α)
  have hmeas_Gm' : AEStronglyMeasurable (fun t => G t * max (-deriv m t) 0)
      (volume.restrict (Ioo 0 T)) := by
    have hm' : Measurable (fun t => max (-deriv m t) 0) :=
      ((measurable_deriv m).neg).max measurable_const
    exact hG_meas.mul hm'.aestronglyMeasurable
  have hint_Ioo : IntegrableOn (fun t => G t * max (-deriv m t) 0) (Ioo 0 T) volume := by
    refine hdom_Ioo.mono' hmeas_Gm' ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h_ae] with t ht hmem
    have hnn : 0 ≤ G t * max (-deriv m t) 0 :=
      mul_nonneg (hG0 t hmem) (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact ht hmem
  have hint_int : IntervalIntegrable (fun t => G t * max (-deriv m t) 0) volume 0 T := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le]
  refine ⟨hint_int, ?_⟩
  have hmono : ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 ≤
      ∫ t in (0 : ℝ)..T, (S t * v t + α * S t) := by
    rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_ae_restrict hint_Ioo hdom_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mpr h_ae)
  rw [intervalIntegral.integral_add hSv_int (hS_int.const_mul α),
    intervalIntegral.integral_const_mul] at hmono
  have hαS : α * ∫ t in (0 : ℝ)..T, S t ≤ α := by
    nlinarith [hS_le1, hα0]
  dsimp [α] at hmono hαS
  linarith

/-- Combined Section 3 bulk inequality:
`-∫_0^T S m ≤ ∫_0^T G (-m')_+ ≤ √(2/5) + 2(1 + c_L / √h) / b`. -/
theorem bulk_integral_bound {S G p m trC v : ℝ → ℝ} {T M h b L : ℝ}
    (hT : 0 ≤ T) (hTM : T ≤ M) (hh : 0 < h) (hb : 0 < b)
    (hS0 : ∀ t ∈ Ioo 0 M, 0 ≤ S t)
    (hS_pos : ∀ t ∈ Ioo 0 T, 0 < S t)
    (hS_int : IntervalIntegrable S volume 0 M)
    (hS_le1 : ∫ t in (0 : ℝ)..M, S t ≤ 1)
    (hG_eq : ∀ t, G t = residual S M t)
    (hp0 : ∀ t ∈ Ioo 0 T, 0 ≤ p t)
    (hGp : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → G t * p t ≤ S t)
    (htr : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → trC t ≤ h + cL L * Real.sqrt h)
    (hv : ∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      speed (G t / S t) (deriv m t) (2 * p t * trC t / (h * b)) ≤ v t)
    (hSm_int : IntervalIntegrable (fun t => S t * m t) volume 0 T)
    (hm0 : Tendsto m (𝓝[>] 0) (𝓝 0))
    (hm_ac : ∀ a u, 0 < a → a ≤ u → u < T → AbsolutelyContinuousOnInterval m a u)
    (hSv_int : IntervalIntegrable (fun t => S t * v t) volume 0 T)
    (hSv_le : ∫ t in (0 : ℝ)..T, S t * v t ≤ Real.sqrt (2 / 5)) :
    IntervalIntegrable (fun t => G t * max (-deriv m t) 0) volume 0 T ∧
      -∫ t in (0 : ℝ)..T, S t * m t ≤ ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 ∧
      ∫ t in (0 : ℝ)..T, G t * max (-deriv m t) 0 ≤
        Real.sqrt (2 / 5) + 2 * (1 + cL L / Real.sqrt h) / b := by
  have hM_nonneg : 0 ≤ M := hT.trans hTM
  have hS_int_T : IntervalIntegrable S volume 0 T := by
    refine hS_int.mono_set ?_
    rw [uIcc_of_le hT, uIcc_of_le hM_nonneg]
    exact Icc_subset_Icc le_rfl hTM
  have hS_T_le1 : ∫ t in (0 : ℝ)..T, S t ≤ 1 := by
    have hS_TM : IntervalIntegrable S volume T M := by
      refine hS_int.mono_set ?_
      rw [uIcc_of_le hTM, uIcc_of_le hM_nonneg]
      exact Icc_subset_Icc hT le_rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hS_int_T hS_TM
    have hrem : 0 ≤ ∫ t in T..M, S t := by
      rw [intervalIntegral.integral_of_le hTM, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
        hS0 t ⟨hT.trans_lt ht.1, ht.2⟩
    linarith
  have hG0 : ∀ t ∈ Ioo 0 T, 0 ≤ G t := by
    intro t ht
    rw [hG_eq t, residual, intervalIntegral.integral_of_le (ht.2.le.trans hTM),
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
      hS0 u ⟨ht.1.trans hu.1, hu.2⟩
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioo 0 T)) := by
    have hac : AbsolutelyContinuousOnInterval (fun x => -∫ u in M..x, S u) 0 M :=
      (hS_int.absolutelyContinuousOnInterval_intervalIntegral (c := M) right_mem_uIcc).neg
    have hcont : ContinuousOn G (Icc 0 M) := by
      refine (by simpa [uIcc_of_le hM_nonneg] using hac.continuousOn :
        ContinuousOn (fun x => -∫ u in M..x, S u) (Icc 0 M)).congr ?_
      intro t _
      rw [hG_eq t, residual, intervalIntegral.integral_symm M t]
    exact (hcont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hTM))).aestronglyMeasurable
      measurableSet_Ioo
  obtain ⟨hGm'_int, hstep2⟩ := integral_residual_mul_posPart_le hT hh hb (cL_nonneg L)
    hS_pos hG0 hp0 hGp htr hv hS_int_T hS_T_le1 hG_meas hSv_int hSv_le
  have hstep1 := neg_integral_bulk_le_posPart_deriv hT hTM hS0 hS_int hG0
    (fun t _ => (hG_eq t).symm.le) hSm_int hm0 hm_ac hGm'_int
  exact ⟨hGm'_int, hstep1, hstep2⟩

/-- Combining the bulk inequality on `[0, T]` (`T = cutoff L`) with the submultiplicative
tail bound on `[T, M]` for a `SurvivalProfile`:
`-∫_0^M S(t) m(t) dt ≤ √(2/5) + 2(1 + c_L / √h) / b + 2 e^{-L/2}`. -/
theorem full_survival_integral_bound {S m trC v : ℝ → ℝ} {M h b L : ℝ}
    (hS : SurvivalProfile S M)
    (hnorm : ∫ t in (0 : ℝ)..M, S t ≤ 1)
    (hL : 0 < L) (hh : 0 < h) (hb : 0 < b)
    (htr : ∀ᵐ t ∂volume, t ∈ Ioo 0 (hS.cutoff L) → trC t ≤ h + cL L * Real.sqrt h)
    (hv : ∀ᵐ t ∂volume, t ∈ Ioo 0 (hS.cutoff L) →
      speed (residual S M t / S t) (deriv m t) (2 * hazard S t * trC t / (h * b)) ≤ v t)
    (hSm_int : IntervalIntegrable (fun t => S t * m t) volume 0 M)
    (hcs : ∀ᵐ t ∂volume, t ∈ Ioo (hS.cutoff L) M → |S t * m t| ≤ Real.sqrt (S t))
    (hm0 : Tendsto m (𝓝[>] 0) (𝓝 0))
    (hm_ac : ∀ a u, 0 < a → a ≤ u → u < hS.cutoff L → AbsolutelyContinuousOnInterval m a u)
    (hSv_int : IntervalIntegrable (fun t => S t * v t) volume 0 (hS.cutoff L))
    (hSv_le : ∫ t in (0 : ℝ)..(hS.cutoff L), S t * v t ≤ Real.sqrt (2 / 5)) :
    -∫ t in (0 : ℝ)..M, S t * m t ≤
      Real.sqrt (2 / 5) + 2 * (1 + cL L / Real.sqrt h) / b + 2 * Real.exp (-L / 2) := by
  let T := hS.cutoff L
  have hT0 : 0 ≤ T := (hS.cutoff_pos hL).le
  have hTM : T ≤ M := hS.cutoff_le hL.le
  have hSm_0T : IntervalIntegrable (fun t => S t * m t) volume 0 T := by
    refine hSm_int.mono_set ?_
    rw [uIcc_of_le hT0, uIcc_of_le hS.M_pos.le]
    exact Icc_subset_Icc le_rfl hTM
  have hSm_TM : IntervalIntegrable (fun t => S t * m t) volume T M := by
    refine hSm_int.mono_set ?_
    rw [uIcc_of_le hTM, uIcc_of_le hS.M_pos.le]
    exact Icc_subset_Icc hT0 le_rfl
  obtain ⟨_, hbulk1, hbulk2⟩ := bulk_integral_bound
    (G := residual S M) (p := hazard S)
    hT0 hTM hh hb
    (fun t ht => hS.nonneg t ht.1.le)
    (fun t ht => hS.pos_Ico t ⟨ht.1.le, ht.2.trans_le hTM⟩)
    (hS.intervalIntegrable_survival le_rfl hS.M_pos.le)
    hnorm
    (fun _ => rfl)
    (fun t ht => hS.hazard_nonneg ⟨ht.1.le, ht.2.trans_le hTM⟩)
    (Eventually.of_forall fun t ht =>
      hS.residual_mul_hazard_le_survival ⟨ht.1.le, ht.2.trans_le hTM⟩)
    htr hv hSm_0T hm0 hm_ac hSv_int hSv_le
  have htail := hS.neg_integral_tail_mul_le hnorm hT0 hTM
    (fun hlt => (hS.survival_cutoff_eq hL hlt).2.le) hSm_TM hcs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hSm_0T hSm_TM
  linarith

end Bulk

/-! ## Geometric realization on convex bodies: superlevel sections and survival -/

section BodySurvival

open scoped ENNReal Pointwise

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ}

theorem zero_mem_interior_body (hQ : Body Q) : (0 : Vec h) ∈ interior Q :=
  mem_interior_iff_mem_nhds.mpr (GammaDilation.origin hQ)

theorem zero_mem_body (hQ : Body Q) : (0 : Vec h) ∈ Q :=
  interior_subset (zero_mem_interior_body hQ)

theorem neg_mem_interior_body (hQ : Body Q) {x : Vec h} (hx : x ∈ interior Q) :
    -x ∈ interior Q := by
  have he : (fun z : Vec h => -z) ⁻¹' Q = Q := Set.ext fun z => (hQ.symm z).symm
  rw [mem_interior_iff_mem_nhds, ← he]
  apply continuous_neg.continuousAt.preimage_mem_nhds
  simpa using mem_interior_iff_mem_nhds.mp hx

/-- An even concave function on an origin-symmetric body attains its maximum at `0`. -/
theorem concave_even_le_at_zero (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (heven : ∀ x ∈ Q, f (-x) = f x) {x : Vec h} (hx : x ∈ Q) :
    f x ≤ f 0 := by
  have hnx : -x ∈ Q := (hQ.symm x).mp hx
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    ext i
    simp
  have h := hc.2 hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [hmid, heven x hx, smul_eq_mul] at h
  linarith

/-- A nonnegative concave function on `Q` with `0 < f 0` is strictly positive on `interior Q`. -/
theorem concave_pos_on_interior (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (hM : 0 < f 0) {x : Vec h} (hx : x ∈ interior Q) :
    0 < f x := by
  have hcont : ContinuousAt (fun δ : ℝ => (1 + δ) • x) 0 := by fun_prop
  have hnhds : interior Q ∈ 𝓝 ((1 + (0 : ℝ)) • x) := by
    simpa using isOpen_interior.mem_nhds hx
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + δ) • x ∈ interior Q :=
    (hcont.eventually_mem hnhds).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ_mem, hδ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδQ : (1 + δ) • x ∈ Q := interior_subset hδ_mem
  have hden : 0 < 1 + δ := by linarith [show (0 : ℝ) < δ from hδ_pos]
  have ha : 0 ≤ 1 / (1 + δ) := by positivity
  have hb : 0 ≤ δ / (1 + δ) := by positivity
  have hab : 1 / (1 + δ) + δ / (1 + δ) = 1 := by field_simp
  have hcomb : (1 / (1 + δ)) • ((1 + δ) • x) + (δ / (1 + δ)) • (0 : Vec h) = x := by
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hden.ne', one_smul]
  have hconc := hc.2 hδQ (zero_mem_body hQ) ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have h1 : 0 ≤ 1 / (1 + δ) * f ((1 + δ) • x) := mul_nonneg ha (hf0 _ hδQ)
  have h2 : 0 < δ / (1 + δ) * f 0 := mul_pos (div_pos hδ_pos hden) hM
  linarith

/-- Globally Borel measurable representative of `f` agreeing with `f` on `interior Q`
and vanishing outside `interior Q`. -/
def intRep (Q : Set (Vec h)) (f : Vec h → ℝ) : Vec h → ℝ :=
  (interior Q).indicator f

theorem measurable_intRep (hc : ConcaveOn ℝ Q f) : Measurable (intRep Q f) := by
  refine measurable_of_restrict_of_restrict_compl (s := interior Q)
    isOpen_interior.measurableSet ?_ ?_
  · have hcont : Continuous ((interior Q).domRestrict f) :=
      continuousOn_iff_continuous_domRestrict.mp hc.continuousOn_interior
    have heq : (interior Q).domRestrict (intRep Q f) = (interior Q).domRestrict f :=
      funext fun x => indicator_of_mem x.property f
    rw [heq]
    exact hcont.measurable
  · have heq : (interior Q)ᶜ.domRestrict (intRep Q f) = fun _ => (0 : ℝ) :=
      funext fun x => indicator_of_notMem x.property f
    rw [heq]
    exact measurable_const

theorem ae_eq_intRep_restrict (hQ : Body Q) (f : Vec h → ℝ) :
    f =ᵐ[volume.restrict Q] intRep Q f := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hQ.compact.measurableSet]
  refine measure_mono_null ?_ (hQ.convex.addHaar_frontier volume)
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_imp] at hx
  obtain ⟨hxQ, hne⟩ := hx
  have hnot_int : x ∉ interior Q := fun hint =>
    hne (indicator_of_mem hint f).symm
  exact ⟨subset_closure hxQ, hnot_int⟩

theorem aestronglyMeasurable_of_concaveOn (hQ : Body Q) (hc : ConcaveOn ℝ Q f) :
    AEStronglyMeasurable f (volume.restrict Q) :=
  (measurable_intRep hc).aestronglyMeasurable.congr (ae_eq_intRep_restrict hQ f).symm

theorem integrableOn_of_concaveOn_even (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x) :
    IntegrableOn f Q volume := by
  refine IntegrableOn.of_bound hQ.compact.measure_lt_top
    (aestronglyMeasurable_of_concaveOn hQ hc) (f 0) ?_
  filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x hx)]
  exact concave_even_le_at_zero hQ hc heven hx

theorem one_le_at_zero (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x)
    (havg : avg Q f = 1) :
    1 ≤ f 0 := by
  have hint := integrableOn_of_concaveOn_even hQ hc hf0 heven
  have hconst : IntegrableOn (fun _ : Vec h => f 0) Q volume :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have hle := Chord.Forward.avg_mono hQ hint hconst fun x hx =>
    concave_even_le_at_zero hQ hc heven hx
  rwa [havg, Chord.Forward.avg_const hQ] at hle

/-- Superlevel body `B_t = closure {x ∈ interior Q | t ≤ f x}` from Section 3. -/
def superlevelBody (Q : Set (Vec h)) (f : Vec h → ℝ) (t : ℝ) : Set (Vec h) :=
  closure {x ∈ interior Q | t ≤ f x}

/-- Normalized survival `S(t) = |B_t| / |Q|`. -/
def bodySurvival (Q : Set (Vec h)) (f : Vec h → ℝ) (t : ℝ) : ℝ :=
  volume.real (superlevelBody Q f t) / volume.real Q

theorem superlevelBody_subset (hQ : Body Q) (f : Vec h → ℝ) (t : ℝ) :
    superlevelBody Q f t ⊆ Q :=
  closure_minimal (fun _ hx => interior_subset hx.1) hQ.compact.isClosed

theorem isCompact_superlevelBody (hQ : Body Q) (f : Vec h → ℝ) (t : ℝ) :
    IsCompact (superlevelBody Q f t) :=
  hQ.compact.of_isClosed_subset isClosed_closure (superlevelBody_subset hQ f t)

theorem convex_superlevelBody (hQ : Body Q) (hc : ConcaveOn ℝ Q f) (t : ℝ) :
    Convex ℝ (superlevelBody Q f t) :=
  ((hc.subset interior_subset hQ.convex.interior).convex_ge t).closure

theorem symm_superlevelBody (hQ : Body Q) (heven : ∀ x ∈ Q, f (-x) = f x) (t : ℝ) :
    ∀ x, x ∈ superlevelBody Q f t ↔ -x ∈ superlevelBody Q f t := by
  let E := {x ∈ interior Q | t ≤ f x}
  have hE_neg : (fun x : Vec h => -x) ⁻¹' E = E := by
    ext x
    simp only [mem_preimage, E, mem_ofPred_eq]
    constructor
    · rintro ⟨hnx, hfnx⟩
      have hx : x ∈ interior Q := by simpa using neg_mem_interior_body hQ hnx
      rw [heven x (interior_subset hx)] at hfnx
      exact ⟨hx, hfnx⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨neg_mem_interior_body hQ hx, by rwa [heven x (interior_subset hx)]⟩
  have hcl : ∀ x ∈ closure E, -x ∈ closure E := by
    intro x hx
    have hmem : x ∈ (fun z : Vec h => -z) ⁻¹' closure E := by
      have hsub := continuous_neg.closure_preimage_subset E
      rw [hE_neg] at hsub
      exact hsub hx
    exact hmem
  intro x
  dsimp [superlevelBody]
  exact ⟨hcl x, fun hnx => by simpa using hcl (-x) hnx⟩

theorem body_superlevelBody (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (heven : ∀ x ∈ Q, f (-x) = f x) {t : ℝ} (ht : t < f 0) :
    Body (superlevelBody Q f t) where
  compact := isCompact_superlevelBody hQ f t
  convex := convex_superlevelBody hQ hc t
  symm := symm_superlevelBody hQ heven t
  full := by
    have h0 : (0 : Vec h) ∈ interior Q := zero_mem_interior_body hQ
    have hcont : ContinuousAt f 0 :=
      hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h0)
    have hnhds : {x : Vec h | t < f x} ∈ 𝓝 (0 : Vec h) :=
      hcont.eventually (lt_mem_nhds ht)
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (Filter.inter_mem (isOpen_interior.mem_nhds h0) hnhds) ?_
    rintro x ⟨hx_int, htx⟩
    exact subset_closure ⟨hx_int, htx.le⟩

theorem superlevelBody_zero (hQ : Body Q) (hf0 : ∀ x ∈ Q, 0 ≤ f x) :
    superlevelBody Q f 0 = Q := by
  have hE : {x ∈ interior Q | 0 ≤ f x} = interior Q := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hf0 x (interior_subset hx)⟩⟩
  dsimp [superlevelBody]
  rw [hE, hQ.convex.closure_interior_eq_closure_of_nonempty_interior hQ.full,
    hQ.compact.isClosed.closure_eq]

theorem superlevelBody_eq_empty_of_gt (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (heven : ∀ x ∈ Q, f (-x) = f x) {t : ℝ} (ht : f 0 < t) :
    superlevelBody Q f t = ∅ := by
  have hE : {x ∈ interior Q | t ≤ f x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    exact (concave_even_le_at_zero hQ hc heven (interior_subset hx)).trans_lt ht
  simp [superlevelBody, hE]

theorem superlevelBody_antitone (Q : Set (Vec h)) (f : Vec h → ℝ) {s t : ℝ} (hst : s ≤ t) :
    superlevelBody Q f t ⊆ superlevelBody Q f s :=
  closure_mono fun _ hx => ⟨hx.1, hst.trans hx.2⟩

theorem interpolates_superlevelBody (hQ : Body Q) (hc : ConcaveOn ℝ Q f) (J : Set ℝ) :
    Interpolates (superlevelBody Q f) J := by
  intro s _ t _ x hx y hy a b ha hb hab
  let Es := {z ∈ interior Q | s ≤ f z}
  let Et := {z ∈ interior Q | t ≤ f z}
  let Est := {z ∈ interior Q | a * s + b * t ≤ f z}
  let φ : Vec h × Vec h → Vec h := fun p => a • p.1 + b • p.2
  have hφ_cont : Continuous φ := by fun_prop
  have hmap : φ '' (Es ×ˢ Et) ⊆ Est := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨hQ.convex.interior hu.1 hv.1 ha hb hab, ?_⟩
    have hconc := hc.2 (interior_subset hu.1) (interior_subset hv.1) ha hb hab
    simp only [smul_eq_mul] at hconc
    nlinarith [hu.2, hv.2, hconc]
  have hmem : (x, y) ∈ closure (Es ×ˢ Et) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact closure_mono hmap (image_closure_subset_closure_image hφ_cont ⟨(x, y), hmem, rfl⟩)

/-- For every `t`, `superlevelBody Q f t` differs from `{x ∈ interior Q | t ≤ f x}` by a
subset of `frontier Q`, hence has the same Lebesgue measure and integrals. -/
theorem ae_eq_superlevelBody_interior (hQ : Body Q) (hc : ConcaveOn ℝ Q f) (t : ℝ) :
    (superlevelBody Q f t : Set (Vec h)) =ᵐ[volume] {x ∈ interior Q | t ≤ f x} := by
  let E := {x ∈ interior Q | t ≤ f x}
  rw [eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null ?_ (hQ.convex.addHaar_frontier volume)
  intro x hx
  have hnot_iff : ¬ (x ∈ superlevelBody Q f t ↔ x ∈ E) := hx
  by_cases hx_E : x ∈ E
  · exact False.elim (hnot_iff ⟨fun _ => hx_E, fun _ => subset_closure hx_E⟩)
  · have hx_cl : x ∈ superlevelBody Q f t := by
      by_contra hx_notcl
      exact hnot_iff ⟨fun h => False.elim (hx_notcl h), fun h => False.elim (hx_E h)⟩
    by_cases hx_int : x ∈ interior Q
    · exfalso
      apply hx_E
      refine ⟨hx_int, ?_⟩
      by_contra! hlt
      have hcont : ContinuousAt f x :=
        hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx_int)
      have hnhds : {z : Vec h | f z < t} ∈ 𝓝 x := hcont.eventually (gt_mem_nhds hlt)
      obtain ⟨z, hz_lt, hz_E⟩ := mem_closure_iff_nhds.mp hx_cl _ hnhds
      exact hz_lt.not_ge hz_E.2
    · exact ⟨subset_closure (superlevelBody_subset hQ f t hx_cl), hx_int⟩

/-- Log-concavity and continuity of `bodySurvival Q f`, assembling a `SurvivalProfile`
for any `1`-normalized nonnegative even concave function on `Q` (in any dimension `h : ℕ`). -/
theorem survivalProfile_bodySurvival (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x)
    (hM : 0 < f 0) :
    SurvivalProfile (bodySurvival Q f) (f 0) := by
  let S := bodySurvival Q f
  let M := f 0
  have hQ_pos : 0 < volume.real Q := hQ.vol_pos
  have h0 : S 0 = 1 := by
    dsimp [S, bodySurvival]
    rw [superlevelBody_zero hQ hf0, div_self hQ_pos.ne']
  have hpos : ∀ t ∈ Ico 0 M, 0 < S t := by
    intro t ht
    exact div_pos (body_superlevelBody hQ hc heven ht.2).vol_pos hQ_pos
  have hle1 : ∀ t ∈ Ico 0 M, S t ≤ 1 := by
    intro t _
    dsimp [S, bodySurvival]
    rw [div_le_one hQ_pos]
    exact measureReal_mono (superlevelBody_subset hQ f t) hQ.compact.measure_lt_top.ne
  have hSM0 : 0 ≤ S M := div_nonneg measureReal_nonneg hQ_pos.le
  have hSM : ∀ t ∈ Ico 0 M, S M ≤ S t := by
    intro t ht
    dsimp [S, bodySurvival]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (superlevelBody_antitone Q f ht.2.le)
        (isCompact_superlevelBody hQ f t).measure_lt_top.ne) hQ_pos.le
  have hzero : ∀ t, M < t → S t = 0 := by
    intro t ht
    dsimp [S, bodySurvival]
    rw [superlevelBody_eq_empty_of_gt hQ hc heven ht, measureReal_empty, zero_div]
  have hlog : ConcaveOn ℝ (Ico 0 M) (fun t => Real.log (S t)) := by
    refine ⟨convex_Ico 0 M, ?_⟩
    intro s hs t ht a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    have hb_lt1 : b < 1 := by linarith
    have ha_eq : a = 1 - b := by linarith
    let e : EuclideanSpace ℝ (Fin h) ≃L[ℝ] Vec h :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)
    have hpres : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin h)
    have hvol_eq : ∀ A : Set (Vec h), volume (e ⁻¹' A) = volume A := fun A =>
      hpres.measure_preimage_emb e.toHomeomorph.measurableEmbedding A
    let Bs := superlevelBody Q f s
    let Bt := superlevelBody Q f t
    let Bst := superlevelBody Q f (a * s + b * t)
    have hsub : (1 - b) • (e ⁻¹' Bs) + b • (e ⁻¹' Bt) ⊆ e ⁻¹' Bst := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      rw [mem_preimage, map_add, map_smul, map_smul, ← ha_eq]
      exact interpolates_superlevelBody hQ hc (Ico 0 M) s hs t ht (e x) hx (e y) hy
        a b ha_pos.le hb_pos.le hab
    have hBt_null : NullMeasurableSet (e ⁻¹' Bt) volume :=
      ((isCompact_superlevelBody hQ f t).measurableSet.preimage
        e.continuous.measurable).nullMeasurableSet
    have hbm := (TauCeti.volume_rpow_mul_volume_rpow_le (A := e ⁻¹' Bs) hBt_null
      hb_pos hb_lt1).trans (measure_mono hsub)
    rw [hvol_eq Bs, hvol_eq Bt, hvol_eq Bst, ← ha_eq] at hbm
    have hfin_st : volume Bst ≠ ∞ :=
      (isCompact_superlevelBody hQ f (a * s + b * t)).measure_lt_top.ne
    have hfin_s : volume Bs ≠ ∞ := (isCompact_superlevelBody hQ f s).measure_lt_top.ne
    have hfin_t : volume Bt ≠ ∞ := (isCompact_superlevelBody hQ f t).measure_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin_st hbm
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
    change volume.real Bs ^ a * volume.real Bt ^ b ≤ volume.real Bst at hreal
    have hQ_split : volume.real Q ^ a * volume.real Q ^ b = volume.real Q := by
      rw [← Real.rpow_add hQ_pos, hab, Real.rpow_one]
    have hS_rpow : S s ^ a * S t ^ b ≤ S (a * s + b * t) := by
      dsimp [S, bodySurvival]
      rw [Real.div_rpow measureReal_nonneg hQ_pos.le,
        Real.div_rpow measureReal_nonneg hQ_pos.le,
        div_mul_div_comm, hQ_split]
      exact div_le_div_of_nonneg_right hreal hQ_pos.le
    have hSs_pos : 0 < S s := hpos s hs
    have hSt_pos : 0 < S t := hpos t ht
    have hlog_le := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hSs_pos a) (Real.rpow_pos_of_pos hSt_pos b)) hS_rpow
    rw [Real.log_mul (Real.rpow_pos_of_pos hSs_pos a).ne' (Real.rpow_pos_of_pos hSt_pos b).ne',
      Real.log_rpow hSs_pos, Real.log_rpow hSt_pos] at hlog_le
    simpa [smul_eq_mul] using hlog_le
  have hcont0 : ContinuousWithinAt S (Ici 0) 0 := by
    let E : ℕ → Set (Vec h) := fun n => {x ∈ interior Q | 1 / ((n : ℝ) + 1) ≤ f x}
    have hE_mono : Monotone E := by
      intro m n hmn x hx
      refine ⟨hx.1, le_trans ?_ hx.2⟩
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hE_union : (⋃ n : ℕ, E n) = interior Q := by
      ext x
      simp only [mem_iUnion, E, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hx, _⟩
        exact hx
      · intro hx
        have hfx : 0 < f x := concave_pos_on_interior hQ hc hf0 hM hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / f x)
        have hlt : 1 / ((n : ℝ) + 1) < f x := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (n : ℝ) * f x := (div_lt_iff₀ hfx).mp hn
          linarith
        exact ⟨n, hx, hlt.le⟩
    have hvol_int : volume (interior Q) = volume Q := by
      have hdiff : Q \ interior Q ⊆ frontier Q := fun x hx =>
        ⟨subset_closure hx.1, hx.2⟩
      have hnull : volume (Q \ interior Q) = 0 :=
        measure_mono_null hdiff (hQ.convex.addHaar_frontier volume)
      have hunion : interior Q ∪ (Q \ interior Q) = Q :=
        union_sdiff_cancel interior_subset
      refine le_antisymm (measure_mono interior_subset) ?_
      calc
        volume Q = volume (interior Q ∪ (Q \ interior Q)) := by rw [hunion]
        _ ≤ volume (interior Q) + volume (Q \ interior Q) := measure_union_le _ _
        _ = volume (interior Q) := by rw [hnull, add_zero]
    have htend_vol : Tendsto (fun n => volume (E n)) atTop (𝓝 (volume Q)) := by
      rw [← hvol_int, ← hE_union]
      exact tendsto_measure_iUnion_atTop hE_mono
    have htend_S_seq : Tendsto (fun n : ℕ => S (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have htoReal : Tendsto (fun n => (volume (E n)).toReal / volume.real Q) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n => (volume (E n)).toReal) atTop (𝓝 (volume.real Q)) :=
          (ENNReal.continuousAt_toReal hQ.compact.measure_lt_top.ne).tendsto.comp htend_vol
        simpa [div_self hQ_pos.ne'] using h1.div_const (volume.real Q)
      refine htoReal.congr fun n => ?_
      dsimp [S, bodySurvival, Measure.real]
      rw [measure_congr (ae_eq_superlevelBody_interior hQ hc (1 / ((n : ℝ) + 1))).symm]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at htend_S_seq
    obtain ⟨N, hN⟩ := htend_S_seq ε hε
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun t ht_mem ht_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_mem] at ht_dist
    have ht_le_1 : S t ≤ 1 := by
      rcases lt_or_ge t M with htM | htM
      · exact hle1 t ⟨ht_mem, htM⟩
      · rcases eq_or_lt_of_le htM with rfl | hgt
        · dsimp [S, bodySurvival]
          rw [div_le_one hQ_pos]
          exact measureReal_mono (superlevelBody_subset hQ f M) hQ.compact.measure_lt_top.ne
        · rw [hzero t hgt]
          exact zero_le_one
    have hSN_le_St : S (1 / ((N : ℝ) + 1)) ≤ S t := by
      dsimp [S, bodySurvival]
      exact div_le_div_of_nonneg_right
        (measureReal_mono (superlevelBody_antitone Q f ht_dist.le)
          (isCompact_superlevelBody hQ f t).measure_lt_top.ne) hQ_pos.le
    have hdistN := hN N le_rfl
    rw [Real.dist_eq] at hdistN
    rw [Real.dist_eq, h0]
    rw [abs_lt] at hdistN ⊢
    exact ⟨by linarith [hdistN.1, hSN_le_St], by linarith [ht_le_1, hε]⟩
  exact SurvivalProfile.of_le_one hM h0 hpos hle1 hSM0 hSM hzero hlog hcont0

end BodySurvival

/-! ## Layer integration, Cauchy–Schwarz, `m(0) = 0`, and conditional covariance deviation -/

section LayerAndMoments

open scoped ENNReal

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ}

/-- Normalized squared-norm observable `Y(x) = (|x|² - h) / b` from Section 3. -/
def normVar (h : ℕ) (b : ℝ) (x : Vec h) : ℝ := (normSq x - (h : ℝ)) / b

/-- Conditional mean `m(t) = 𝔼[Y | X ∈ B_t]` on the superlevel body `B_t`. -/
def condMean (Q : Set (Vec h)) (f : Vec h → ℝ) (b t : ℝ) : ℝ :=
  avg (superlevelBody Q f t) (normVar h b)

/-- Layer integration on `Q`: for any integrable observable `g` on `Q`,
`t ↦ S(t) avg_{B_t}(g)` is interval integrable on `0..f(0)` and
`avg_Q (f * g) = ∫_0^{f(0)} S(t) avg_{B_t}(g) dt`. -/
theorem layer_integral_avg (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x)
    {g : Vec h → ℝ} (hg : IntegrableOn g Q volume) :
    IntegrableOn (fun x => f x * g x) Q volume ∧
      IntervalIntegrable
        (fun t => bodySurvival Q f t * avg (superlevelBody Q f t) g) volume 0 (f 0) ∧
      avg Q (fun x => f x * g x) =
        ∫ t in (0 : ℝ)..(f 0), bodySurvival Q f t * avg (superlevelBody Q f t) g := by
  let M := f 0
  have hM0 : 0 ≤ M := hf0 0 (zero_mem_body hQ)
  have hfg_int : IntegrableOn (fun x => f x * g x) Q volume := by
    refine (hg.norm.const_mul M).mono'
      ((aestronglyMeasurable_of_concaveOn hQ hc).mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x hx)]
    exact mul_le_mul_of_nonneg_right (concave_even_le_at_zero hQ hc heven hx) (abs_nonneg _)
  rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
  · have hM_zero' : f 0 = 0 := hM_zero.symm
    refine ⟨hfg_int, ?_, ?_⟩
    · rw [hM_zero']
    · rw [hM_zero', intervalIntegral.integral_same]
      have hzero_on : ∀ x ∈ Q, f x * g x = 0 := by
        intro x hx
        have hfx : f x = 0 := le_antisymm
          ((concave_even_le_at_zero hQ hc heven hx).trans hM_zero'.le) (hf0 x hx)
        simp [hfx]
      rw [avg, setIntegral_congr_fun hQ.compact.measurableSet hzero_on]
      simp
  let f₀ := intRep Q f
  have hf₀_meas : Measurable f₀ := measurable_intRep hc
  let μQ : Measure (Vec h) := volume.restrict Q
  let μT : Measure ℝ := volume.restrict (Ioo 0 M)
  have : IsFiniteMeasure μQ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ.compact.measure_lt_top⟩
  have : IsFiniteMeasure μT := ⟨by simp⟩
  let layer : Vec h → ℝ → ℝ := fun x t => if t ≤ f₀ x then g x else 0
  have hS_meas : MeasurableSet {p : Vec h × ℝ | p.2 ≤ f₀ p.1} :=
    measurableSet_le measurable_snd (hf₀_meas.comp measurable_fst)
  have hg_prod : Integrable (fun p : Vec h × ℝ => g p.1) (μQ.prod μT) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μT := integrable_const 1
    simpa using hg.integrable.op_fst_snd (op := (· * ·)) continuous_mul
      ⟨1, fun a b => by simp⟩ h1
  have hlayer_eq : Function.uncurry layer =
      {p : Vec h × ℝ | p.2 ≤ f₀ p.1}.indicator (fun p => g p.1) := by
    ext ⟨x, t⟩
    by_cases h : t ≤ f₀ x <;> simp [layer, h]
  have hlayer_int : Integrable (Function.uncurry layer) (μQ.prod μT) := by
    rw [hlayer_eq]
    exact hg_prod.indicator hS_meas
  have hswap := integral_integral_swap hlayer_int
  have h_left : (∫ x, (∫ t, layer x t ∂μT) ∂μQ) = ∫ x in Q, f x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_intRep_restrict hQ f, ae_restrict_mem hQ.compact.measurableSet]
      with x hfx_eq hxQ
    have hfx_eq' : f₀ x = f x := hfx_eq.symm
    have hfx0 : 0 ≤ f₀ x := hfx_eq' ▸ hf0 x hxQ
    have hfxM : f₀ x ≤ M := hfx_eq' ▸ concave_even_le_at_zero hQ hc heven hxQ
    have hind : (fun t => layer x t) = (Iic (f₀ x)).indicator (fun _ => g x) := by
      ext t
      by_cases ht : t ≤ f₀ x <;> simp [layer, ht]
    change (∫ t in Ioo 0 M, layer x t) = f x * g x
    rw [hind, setIntegral_indicator measurableSet_Iic]
    rcases eq_or_lt_of_le hfxM with h_eq | h_lt
    · have hinter : Ioo 0 M ∩ Iic (f₀ x) = Ioo 0 M := by
        rw [h_eq]
        exact inter_eq_left.mpr fun t ht => ht.2.le
      rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        sub_zero, max_eq_left hM_pos.le, ← h_eq, hfx_eq']
    · have hinter : Ioo 0 M ∩ Iic (f₀ x) = Ioc 0 (f₀ x) := by
        ext t
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt h_lt⟩, h.2⟩⟩
      rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
        sub_zero, max_eq_left hfx0, hfx_eq']
  have h_right_fn : ∀ t ∈ Ioo 0 M,
      (∫ x, layer x t ∂μQ) =
        volume.real Q * (bodySurvival Q f t * avg (superlevelBody Q f t) g) := by
    intro t ht
    let E := {x ∈ interior Q | t ≤ f x}
    have hEq_ind : ∀ x ∈ Q, layer x t = E.indicator g x := by
      intro x _
      dsimp [layer, f₀, intRep, E]
      by_cases hx_int : x ∈ interior Q
      · simp only [indicator_of_mem hx_int]
        by_cases htf : t ≤ f x <;> simp [hx_int, htf]
      · have hnot : ¬ t ≤ (0 : ℝ) := not_le.mpr ht.1
        simp [hx_int, hnot]
    have hBt_body : Body (superlevelBody Q f t) := body_superlevelBody hQ hc heven ht.2
    have hBt_pos : 0 < volume.real (superlevelBody Q f t) := hBt_body.vol_pos
    have hE_meas : MeasurableSet E := by
      have heqE : E = interior Q ∩ {x | t ≤ f₀ x} := by
        ext x
        simp only [E, mem_inter_iff, mem_ofPred_eq, f₀, intRep]
        constructor
        · rintro ⟨hx, htf⟩
          exact ⟨hx, by rwa [indicator_of_mem hx]⟩
        · rintro ⟨hx, htf⟩
          exact ⟨hx, by rwa [indicator_of_mem hx] at htf⟩
      rw [heqE]
      exact isOpen_interior.measurableSet.inter (measurableSet_le measurable_const hf₀_meas)
    have hQE : Q ∩ E = E := inter_eq_right.mpr fun _ (hx : _ ∈ E) => interior_subset hx.1
    calc
      (∫ x in Q, layer x t)
        = ∫ x in Q, E.indicator g x := setIntegral_congr_fun hQ.compact.measurableSet hEq_ind
      _ = ∫ x in Q ∩ E, g x := setIntegral_indicator hE_meas
      _ = ∫ x in E, g x := by rw [hQE]
      _ = ∫ x in superlevelBody Q f t, g x :=
          setIntegral_congr_set (ae_eq_superlevelBody_interior hQ hc t).symm
      _ = volume.real Q * (bodySurvival Q f t * avg (superlevelBody Q f t) g) := by
          dsimp [bodySurvival, avg]
          have hQ_pos : 0 < volume.real Q := hQ.vol_pos
          field_simp
  have hprod_right : Integrable (fun t => ∫ x, layer x t ∂μQ) μT :=
    hlayer_int.integral_prod_right
  have hint_Ioo : IntegrableOn
      (fun t => bodySurvival Q f t * avg (superlevelBody Q f t) g) (Ioo 0 M) volume := by
    have hQ_pos : 0 < volume.real Q := hQ.vol_pos
    refine (hprod_right.div_const (volume.real Q)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h_right_fn t ht, mul_div_cancel_left₀ _ hQ_pos.ne']
  have hint_int : IntervalIntegrable
      (fun t => bodySurvival Q f t * avg (superlevelBody Q f t) g) volume 0 M := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hM_pos.le]
  refine ⟨hfg_int, hint_int, ?_⟩
  have h_right : (∫ t, (∫ x, layer x t ∂μQ) ∂μT) =
      volume.real Q * ∫ t in (0 : ℝ)..M, bodySurvival Q f t * avg (superlevelBody Q f t) g := by
    rw [intervalIntegral.integral_of_le hM_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo h_right_fn
  have hQ_pos : 0 < volume.real Q := hQ.vol_pos
  rw [avg, ← h_left, hswap, h_right, mul_div_cancel_left₀ _ hQ_pos.ne']

/-- Layer integration of `1` gives `∫_0^{f(0)} S(t) dt = avg_Q f`. -/
theorem integral_bodySurvival_eq_avg (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x) :
    ∫ t in (0 : ℝ)..(f 0), bodySurvival Q f t = avg Q f := by
  have h1 : IntegrableOn (fun _ : Vec h => (1 : ℝ)) Q volume :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  obtain ⟨_, _, hlay⟩ := layer_integral_avg hQ hc hf0 heven h1
  have hM0 : 0 ≤ f 0 := hf0 0 (zero_mem_body hQ)
  have hcongr : ∫ t in (0 : ℝ)..(f 0), bodySurvival Q f t * avg (superlevelBody Q f t) (fun _ => 1) =
      ∫ t in (0 : ℝ)..(f 0), bodySurvival Q f t := by
    rw [intervalIntegral.integral_of_le hM0, intervalIntegral.integral_of_le hM0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [Chord.Forward.avg_const (body_superlevelBody hQ hc heven ht.2), mul_one]
  simpa [mul_one, hcongr] using hlay.symm

theorem residual_bodySurvival_zero (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x) (havg : avg Q f = 1) :
    residual (bodySurvival Q f) (f 0) 0 = 1 := by
  dsimp [residual]
  rw [integral_bodySurvival_eq_avg hQ hc hf0 heven, havg]

theorem continuous_normSq : Continuous (normSq : Vec h → ℝ) := by
  have heq : (normSq : Vec h → ℝ) = fun x => ∑ i : Fin h, x i * x i := by
    ext x
    simp [normSq, dotProduct]
  rw [heq]
  fun_prop

theorem continuous_normVar (b : ℝ) : Continuous (normVar h b) := by
  unfold normVar
  have hcont := continuous_normSq (h := h)
  fun_prop

theorem integrableOn_normVar_pow (hQ : Body Q) (b : ℝ) (k : ℕ) :
    IntegrableOn (fun x => normVar h b x ^ k) Q volume :=
  ((continuous_normVar b).pow k).continuousOn.integrableOn_compact hQ.compact

/-- Layer integration for `Y(x) = (|x|² - h) / b`:
`avg_Q (f * Y) = ∫_0^{f(0)} S(t) m(t) dt` and `-avg_Q (f * Y) = -∫_0^{f(0)} S(t) m(t) dt`. -/
theorem layer_integral_condMean (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x) (b : ℝ) :
    IntervalIntegrable (fun t => bodySurvival Q f t * condMean Q f b t) volume 0 (f 0) ∧
      avg Q (fun x => f x * normVar h b x) =
        ∫ t in (0 : ℝ)..(f 0), bodySurvival Q f t * condMean Q f b t := by
  have hY : IntegrableOn (normVar h b) Q volume := by
    simpa using integrableOn_normVar_pow hQ b 1
  obtain ⟨_, hint, hlay⟩ := layer_integral_avg hQ hc hf0 heven hY
  exact ⟨hint, hlay⟩

/-- Expressing `h - 𝔼[f(X)|X|²]` via `-∫_0^{f(0)} S(t) m(t) dt`. -/
theorem dim_sub_avg_mul_normSq (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x)
    (havg : avg Q f = 1) {b : ℝ} (hb : b ≠ 0) :
    (h : ℝ) - avg Q (fun x => f x * normSq x) =
      b * (-∫ t in (0 : ℝ)..(f 0), bodySurvival Q f t * condMean Q f b t) := by
  have hf_int := integrableOn_of_concaveOn_even hQ hc hf0 heven
  have hY_int : IntegrableOn (normVar h b) Q volume := by
    simpa using integrableOn_normVar_pow hQ b 1
  obtain ⟨hfY_int, _, _⟩ := layer_integral_avg hQ hc hf0 heven hY_int
  obtain ⟨_, hlay_m⟩ := layer_integral_condMean hQ hc hf0 heven b
  have hident : (fun x : Vec h => f x * normSq x) =
      fun x => (h : ℝ) * f x + b * (f x * normVar h b x) := by
    ext x
    dsimp [normVar]
    field_simp
    ring
  rw [hident, Chord.Forward.avg_add (hf_int.const_mul (h : ℝ)) (hfY_int.const_mul b),
    Chord.Forward.avg_mul, Chord.Forward.avg_mul, havg, mul_one, hlay_m]
  ring

theorem normSq_eq_quad_one (x : Vec h) : normSq x = quad (1 : Mat h) x := by
  unfold normSq quad
  rw [Matrix.one_mulVec]

theorem avg_normSq_of_cov_one (hQ : Body Q) (hi : cov Q = 1) :
    avg Q normSq = (h : ℝ) := by
  rw [show (normSq : Vec h → ℝ) = quad (1 : Mat h) from funext normSq_eq_quad_one,
    GammaDilation.mean hQ hi (1 : Mat h), Matrix.trace_one, Fintype.card_fin]

/-- When `cov Q = 1` and `f ≥ 0` on `Q`, `m(0) = 0`. -/
theorem condMean_zero (hQ : Body Q) (hi : cov Q = 1)
    (hf0 : ∀ x ∈ Q, 0 ≤ f x) (b : ℝ) :
    condMean Q f b 0 = 0 := by
  dsimp [condMean]
  rw [superlevelBody_zero hQ hf0]
  have hn_int : IntegrableOn normSq Q volume :=
    continuous_normSq.continuousOn.integrableOn_compact hQ.compact
  have hc_int : IntegrableOn (fun _ : Vec h => (h : ℝ)) Q volume :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have heq : normVar h b = fun x => (1 / b) * (normSq x - (h : ℝ)) := by
    ext x
    dsimp [normVar]
    ring
  rw [heq, Chord.Forward.avg_mul, Chord.Forward.avg_sub hn_int hc_int,
    avg_normSq_of_cov_one hQ hi, Chord.Forward.avg_const hQ, sub_self, mul_zero]

/-- Cauchy–Schwarz for uniform averages on `Q`. -/
theorem avg_mul_sq_le (hQ : Body Q) {u w : Vec h → ℝ}
    (hu2 : IntegrableOn (fun x => u x ^ 2) Q volume)
    (hw2 : IntegrableOn (fun x => w x ^ 2) Q volume)
    (huw : IntegrableOn (fun x => u x * w x) Q volume) :
    avg Q (fun x => u x * w x) ^ 2 ≤
      avg Q (fun x => u x ^ 2) * avg Q (fun x => w x ^ 2) := by
  have hquad : ∀ y : ℝ,
      0 ≤ avg Q (fun x => w x ^ 2) * (y * y) +
        (2 * avg Q (fun x => u x * w x)) * y + avg Q (fun x => u x ^ 2) := by
    intro y
    have hi1 : IntegrableOn (fun x => y ^ 2 * w x ^ 2) Q volume := hw2.const_mul (y ^ 2)
    have hi2 : IntegrableOn (fun x => (2 * y) * (u x * w x)) Q volume := huw.const_mul (2 * y)
    have hi12 : IntegrableOn (fun x => y ^ 2 * w x ^ 2 + (2 * y) * (u x * w x)) Q volume :=
      hi1.add hi2
    have h0 : avg Q (fun _ => (0 : ℝ)) ≤
        avg Q (fun x => (y ^ 2 * w x ^ 2 + (2 * y) * (u x * w x)) + u x ^ 2) := by
      refine Chord.Forward.avg_mono hQ
        (integrableOn_const hQ.compact.measure_lt_top.ne) (hi12.add hu2) ?_
      intro x _
      nlinarith [sq_nonneg (u x + y * w x)]
    rw [Chord.Forward.avg_const hQ, Chord.Forward.avg_add hi12 hu2,
      Chord.Forward.avg_add hi1 hi2, Chord.Forward.avg_mul, Chord.Forward.avg_mul] at h0
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- Subset Cauchy–Schwarz: if `B ⊆ Q` is measurable and `avg_Q (g²) ≤ 1`, then
`(|B| / |Q| * avg_B g)² ≤ |B| / |Q|` and `||B| / |Q| * avg_B g| ≤ √(|B| / |Q|)`. -/
theorem abs_subset_avg_le_sqrt (hQ : Body Q) {B : Set (Vec h)}
    (hB_sub : B ⊆ Q) (hB_meas : MeasurableSet B)
    {g : Vec h → ℝ} (hg : IntegrableOn g Q volume)
    (hg2 : IntegrableOn (fun x => g x ^ 2) Q volume)
    (hg2_le : avg Q (fun x => g x ^ 2) ≤ 1) :
    |(volume.real B / volume.real Q) * avg B g| ≤
      Real.sqrt (volume.real B / volume.real Q) := by
  have hQ_pos : 0 < volume.real Q := hQ.vol_pos
  by_cases hB0 : volume.real B = 0
  · simp [hB0]
  have hB_pos : 0 < volume.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
  let u : Vec h → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hu2_eq : (fun x => u x ^ 2) = u := by
    ext x
    by_cases hx : x ∈ B <;> simp [u, hx]
  have hu_int : IntegrableOn u Q volume :=
    (integrableOn_const hQ.compact.measure_lt_top.ne).indicator hB_meas
  have hu2_int : IntegrableOn (fun x => u x ^ 2) Q volume := hu2_eq.symm ▸ hu_int
  have huw_eq : (fun x => u x * g x) = B.indicator g := by
    ext x
    by_cases hx : x ∈ B <;> simp [u, hx]
  have huw_int : IntegrableOn (fun x => u x * g x) Q volume :=
    huw_eq.symm ▸ (hg.indicator hB_meas)
  have hcs := avg_mul_sq_le hQ hu2_int hg2 huw_int
  have havg_u : avg Q (fun x => u x ^ 2) = volume.real B / volume.real Q := by
    rw [hu2_eq]
    unfold avg
    rw [setIntegral_indicator hB_meas, inter_eq_right.mpr hB_sub,
      setIntegral_const, smul_eq_mul, mul_one]
  have havg_uw : avg Q (fun x => u x * g x) = (volume.real B / volume.real Q) * avg B g := by
    rw [huw_eq]
    unfold avg
    rw [setIntegral_indicator hB_meas, inter_eq_right.mpr hB_sub]
    field_simp
  rw [havg_u, havg_uw] at hcs
  have hsq : ((volume.real B / volume.real Q) * avg B g) ^ 2 ≤
      volume.real B / volume.real Q := by
    calc
      _ ≤ (volume.real B / volume.real Q) * avg Q (fun x => g x ^ 2) := hcs
      _ ≤ (volume.real B / volume.real Q) * 1 :=
          mul_le_mul_of_nonneg_left hg2_le (by positivity)
      _ = volume.real B / volume.real Q := mul_one _
  exact Real.abs_le_sqrt hsq

/-- Centered subset Cauchy–Schwarz: if additionally `avg_Q g = 0`, applying subset
Cauchy–Schwarz to `Q \ B` yields `||B| / |Q| * avg_B g| ≤ √(1 - |B| / |Q|)`. -/
theorem abs_subset_avg_le_sqrt_one_sub (hQ : Body Q) {B : Set (Vec h)}
    (hB_sub : B ⊆ Q) (hB_meas : MeasurableSet B)
    {g : Vec h → ℝ} (hg : IntegrableOn g Q volume)
    (hg2 : IntegrableOn (fun x => g x ^ 2) Q volume)
    (hg0 : avg Q g = 0) (hg2_le : avg Q (fun x => g x ^ 2) ≤ 1) :
    |(volume.real B / volume.real Q) * avg B g| ≤
      Real.sqrt (1 - volume.real B / volume.real Q) := by
  have hQ_pos : 0 < volume.real Q := hQ.vol_pos
  by_cases hB0 : volume.real B = 0
  · simp [hB0]
  have hB_pos : 0 < volume.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
  let Bc := Q \ B
  have hBc_sub : Bc ⊆ Q := sdiff_subset
  have hBc_meas : MeasurableSet Bc := hQ.compact.measurableSet.diff hB_meas
  have hB_fin : volume B ≠ ∞ :=
    ((measure_mono hB_sub).trans_lt hQ.compact.measure_lt_top).ne
  have hBc_fin : volume Bc ≠ ∞ :=
    ((measure_mono hBc_sub).trans_lt hQ.compact.measure_lt_top).ne
  have hvol_sum : volume.real B + volume.real Bc = volume.real Q := by
    have hunion : B ∪ Bc = Q := union_sdiff_cancel hB_sub
    have hdisj : Disjoint B Bc := disjoint_sdiff_self_right
    rw [← measureReal_union hdisj hBc_meas hB_fin hBc_fin, hunion]
  have hint_sum : (∫ x in B, g x) + (∫ x in Bc, g x) = 0 := by
    have hunion : B ∪ Bc = Q := union_sdiff_cancel hB_sub
    have hdisj : Disjoint B Bc := disjoint_sdiff_self_right
    rw [← setIntegral_union hdisj hBc_meas (hg.mono_set hB_sub) (hg.mono_set hBc_sub), hunion]
    have havg0 : (∫ x in Q, g x) / volume.real Q = 0 := hg0
    exact (div_eq_zero_iff.mp havg0).resolve_right hQ_pos.ne'
  have hfrac_Bc : volume.real Bc / volume.real Q = 1 - volume.real B / volume.real Q := by
    have hBc_eq : volume.real Bc = volume.real Q - volume.real B := by linarith
    rw [hBc_eq, sub_div, div_self hQ_pos.ne']
  by_cases hBc0 : volume.real Bc = 0
  · have hintB0 : ∫ x in B, g x = 0 := by
      have hvolBc : volume Bc = 0 := by
        by_contra hne
        exact (ENNReal.toReal_pos hne hBc_fin).ne' hBc0
      have hBc_int0 : ∫ x in Bc, g x = 0 := by simp [Measure.restrict_eq_zero.mpr hvolBc]
      linarith
    have havgB0 : avg B g = 0 := by simp [avg, hintB0]
    rw [havgB0, mul_zero, abs_zero]
    exact Real.sqrt_nonneg _
  · have hrel : (volume.real B / volume.real Q) * avg B g =
        -((volume.real Bc / volume.real Q) * avg Bc g) := by
      unfold avg
      field_simp
      linarith [hint_sum]
    rw [hrel, abs_neg, ← hfrac_Bc]
    exact abs_subset_avg_le_sqrt hQ hBc_sub hBc_meas hg hg2 hg2_le

/-- Polynomial bound `High.K h * h - High.μ h * h² ≤ 1.49 * h` for all `h : ℕ`. -/
theorem high_variance_normSq_coeff_le (d : ℕ) :
    High.K d * (d : ℝ) - High.μ d * (d : ℝ) ^ 2 ≤ 1.49 * (d : ℝ) := by
  unfold High.K High.μ High.q
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hden1 : (0 : ℝ) < (d : ℝ) + 3 := by positivity
  have hden2 : (0 : ℝ) < (d : ℝ) + 4 := by positivity
  field_simp
  nlinarith [sq_nonneg (d : ℝ)]

/-- From `Inputs.QuadraticVariance`, `𝔼_Q[Y²] ≤ 1 - 1 / b(h, L)² ≤ 1` for `Y = (|X|² - h) / b(h, L)`. -/
theorem avg_normVar_sq_le (hp : Inputs.QuadraticVariance) {L : ℝ}
    (hh : 1 ≤ h) (hQ : Body Q) (hi : cov Q = 1) :
    avg Q (fun x => normVar h (bParam h L) x ^ 2) ≤ 1 - 1 / bParam h L ^ 2 ∧
      avg Q (fun x => normVar h (bParam h L) x ^ 2) ≤ 1 := by
  let b := bParam h L
  have hb_pos : 0 < b := bParam_pos (Nat.cast_nonneg h)
  have hvar := uniform_variance hp hh hQ hi (1 : Mat h) Matrix.isSymm_one
  have hone_mul : (1 : Mat h) * 1 = 1 := mul_one 1
  rw [hone_mul, Matrix.trace_one, Fintype.card_fin] at hvar
  have hvar_le : variance Q (quad (1 : Mat h)) ≤ 1.49 * (h : ℝ) :=
    hvar.trans (high_variance_normSq_coeff_le h)
  have h149_le : 1.49 * (h : ℝ) ≤ b ^ 2 - 1 := by
    dsimp [b]
    rw [bParam_sq_sub_one (Nat.cast_nonneg h)]
    have hc := cL_nonneg L
    have hs := Real.sqrt_nonneg h
    nlinarith [mul_nonneg hc hs, sq_nonneg (cL L)]
  -- Express `avg Q (normVar²)` as `variance Q (quad 1) / b²`
  have hY2_eq : avg Q (fun x => normVar h b x ^ 2) =
      variance Q (quad (1 : Mat h)) / b ^ 2 := by
    have hn2_int : IntegrableOn (fun x => normSq x ^ 2) Q volume :=
      (continuous_normSq.pow 2).continuousOn.integrableOn_compact hQ.compact
    have hn1_int : IntegrableOn (fun x => 2 * (h : ℝ) * normSq x) Q volume :=
      (continuous_const.mul continuous_normSq).continuousOn.integrableOn_compact hQ.compact
    have hc_int : IntegrableOn (fun _ : Vec h => (h : ℝ) ^ 2) Q volume :=
      integrableOn_const hQ.compact.measure_lt_top.ne
    have hn21_int : IntegrableOn (fun x => normSq x ^ 2 - 2 * (h : ℝ) * normSq x) Q volume :=
      hn2_int.sub hn1_int
    have hexpand : (fun x : Vec h => normVar h b x ^ 2) =
        fun x => (1 / b ^ 2) * ((normSq x ^ 2 - 2 * (h : ℝ) * normSq x) + (h : ℝ) ^ 2) := by
      ext x
      dsimp [normVar]
      ring
    rw [hexpand, Chord.Forward.avg_mul,
      Chord.Forward.avg_add hn21_int hc_int,
      Chord.Forward.avg_sub hn2_int hn1_int,
      Chord.Forward.avg_mul, avg_normSq_of_cov_one hQ hi,
      Chord.Forward.avg_const hQ]
    unfold variance
    have hquad1 : quad (1 : Mat h) = normSq := funext fun x => (normSq_eq_quad_one x).symm
    rw [hquad1, avg_normSq_of_cov_one hQ hi]
    field_simp
    ring
  have hbound1 : avg Q (fun x => normVar h b x ^ 2) ≤ 1 - 1 / b ^ 2 := by
    rw [hY2_eq]
    calc
      variance Q (quad (1 : Mat h)) / b ^ 2
        ≤ (b ^ 2 - 1) / b ^ 2 :=
          div_le_div_of_nonneg_right (hvar_le.trans h149_le) (sq_nonneg b)
      _ = 1 - 1 / b ^ 2 := by rw [sub_div, div_self (pow_ne_zero 2 hb_pos.ne')]
  have hinv_nn : (0 : ℝ) ≤ 1 / b ^ 2 := by positivity
  exact ⟨hbound1, hbound1.trans (by linarith)⟩

/-- Pointwise Cauchy–Schwarz `|S(t) m(t)| ≤ √S(t)` on all levels `t : ℝ`. -/
theorem abs_bodySurvival_mul_condMean_le_sqrt (hp : Inputs.QuadraticVariance)
    {L : ℝ} (hh : 1 ≤ h) (hQ : Body Q) (hi : cov Q = 1) (f : Vec h → ℝ) (t : ℝ) :
    |bodySurvival Q f t * condMean Q f (bParam h L) t| ≤
      Real.sqrt (bodySurvival Q f t) := by
  exact abs_subset_avg_le_sqrt hQ (superlevelBody_subset hQ f t)
    (isCompact_superlevelBody hQ f t).measurableSet
    (by simpa using integrableOn_normVar_pow hQ (bParam h L) 1)
    (integrableOn_normVar_pow hQ (bParam h L) 2)
    (avg_normVar_sq_le hp hh hQ hi).2

/-- Given `Inputs.QuadraticVariance`, the conditional mean satisfies `m(t) → 0 = m(0)`
as `t → 0+` on an isotropic origin-symmetric body of dimension `h ≥ 1` for an even,
nonnegative concave weight `f` with `f 0 > 0`. No boundary regularity of `f` is required. -/
theorem tendsto_condMean_nhdsGT_zero (hp : Inputs.QuadraticVariance)
    {L : ℝ} (hh : 1 ≤ h) (hQ : Body Q) (hi : cov Q = 1)
    (hc : ConcaveOn ℝ Q f) (hf0 : ∀ x ∈ Q, 0 ≤ f x) (heven : ∀ x ∈ Q, f (-x) = f x)
    (hM : 0 < f 0) :
    Tendsto (condMean Q f (bParam h L)) (𝓝[>] 0) (𝓝 0) := by
  let S := bodySurvival Q f
  let m := condMean Q f (bParam h L)
  have hprof : SurvivalProfile S (f 0) := survivalProfile_bodySurvival hQ hc hf0 heven hM
  have hS_tend : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc0 : ContinuousWithinAt S (Ici 0) 0 := hprof.cont_zero
    simpa [hprof.at_zero] using (hc0.mono Ioi_subset_Ici_self).tendsto
  have hSm_tend : Tendsto (fun t => S t * m t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun t => Real.sqrt (1 - S t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub : Tendsto (fun t => (1 : ℝ) - S t) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub hS_tend
      rw [sub_self] at hsub
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hY0 : avg Q (normVar h (bParam h L)) = 0 := by
      have heq := condMean_zero (f := f) hQ hi hf0 (bParam h L)
      dsimp [condMean] at heq
      rwa [superlevelBody_zero hQ hf0] at heq
    have habs_tend : Tendsto (fun t => |S t * m t|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _)
        (fun t => abs_subset_avg_le_sqrt_one_sub hQ
          (superlevelBody_subset hQ f t)
          (isCompact_superlevelBody hQ f t).measurableSet
          (by simpa using integrableOn_normVar_pow hQ (bParam h L) 1)
          (integrableOn_normVar_pow hQ (bParam h L) 2)
          hY0 (avg_normVar_sq_le hp hh hQ hi).2) hupper
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs_tend)
  have hdiv : Tendsto (fun t => (S t * m t) / S t) (𝓝[>] (0 : ℝ)) (𝓝 (0 / 1)) :=
    hSm_tend.div hS_tend one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hM] with t ht
  exact mul_div_cancel_left₀ (m t) (hprof.pos_Ico t ⟨ht.1.le, ht.2⟩).ne'

theorem cov_isSymm (A : Set (Vec h)) : (cov A).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, cov, mul_comm]

theorem trace_cov_nonneg (A : Set (Vec h)) : 0 ≤ (cov A).trace := by
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (∫ x in A, x i * x i) / volume.real A
  exact div_nonneg (integral_nonneg fun x => mul_self_nonneg (x i)) measureReal_nonneg

theorem measurable_trace_cov_superlevelBody (hQ : Body Q) (f : Vec h → ℝ) :
    Measurable (fun t => (cov (superlevelBody Q f t)).trace) := by
  have hvol_anti : Antitone (fun t => volume.real (superlevelBody Q f t)) := fun s t hst =>
    measureReal_mono (superlevelBody_antitone Q f hst)
      (isCompact_superlevelBody hQ f s).measure_lt_top.ne
  have hint_anti : ∀ i : Fin h,
      Antitone (fun t => ∫ x in superlevelBody Q f t, x i * x i) := by
    intro i s t hst
    have hi : IntegrableOn (fun x : Vec h => x i * x i) (superlevelBody Q f s) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact
        (isCompact_superlevelBody hQ f s)
    exact setIntegral_mono_set hi
      (Eventually.of_forall fun x => mul_self_nonneg (x i))
      (Eventually.of_forall (superlevelBody_antitone Q f hst))
  have heq : (fun t => (cov (superlevelBody Q f t)).trace) =
      fun t => ∑ i : Fin h,
        (∫ x in superlevelBody Q f t, x i * x i) / volume.real (superlevelBody Q f t) := by
    ext t
    rfl
  rw [heq]
  exact Finset.measurable_sum _ fun i _ => (hint_anti i).measurable.div hvol_anti.measurable

/-- Conditional covariance Frobenius deviation on `{V ≤ L}`:
for any `t ∈ [0, f 0)` with `-log S(t) ≤ L`,
`‖C_t - I‖_F² = tr((C_t - I)²) ≤ c_L² = 5.49 (e^L - 1)` and `tr C_t ≤ h + c_L √h`. -/
theorem cov_superlevelBody_frob_and_trace_le (hp : Inputs.QuadraticVariance)
    {L t : ℝ} (hL : 0 ≤ L) (hh : 1 ≤ h) (hQ : Body Q) (hi : cov Q = 1)
    (hc : ConcaveOn ℝ Q f) (heven : ∀ x ∈ Q, f (-x) = f x)
    (ht : t < f 0) (hV : -Real.log (bodySurvival Q f t) ≤ L) :
    ((cov (superlevelBody Q f t) - 1) * (cov (superlevelBody Q f t) - 1)).trace ≤ cL L ^ 2 ∧
      (cov (superlevelBody Q f t)).trace ≤ (h : ℝ) + cL L * Real.sqrt h := by
  let B := superlevelBody Q f t
  let S := bodySurvival Q f t
  let C := cov B
  let Δ : Mat h := C - 1
  have hB_body : Body B := body_superlevelBody hQ hc heven ht
  have hB_sub : B ⊆ Q := superlevelBody_subset hQ f t
  have hB_meas : MeasurableSet B := hB_body.compact.measurableSet
  have hQ_pos : 0 < volume.real Q := hQ.vol_pos
  have hB_pos : 0 < volume.real B := hB_body.vol_pos
  have hS_pos : 0 < S := div_pos hB_pos hQ_pos
  have hΔ_symm : Δ.IsSymm := (cov_isSymm B).sub Matrix.isSymm_one
  -- Test functions on `Q`: `u(x) = 1_B(x) / S - 1` and `w(x) = quad Δ x - tr Δ`
  let u : Vec h → ℝ := fun x => B.indicator (fun _ => 1 / S) x - 1
  let w : Vec h → ℝ := fun x => quad Δ x - Δ.trace
  have hquad_cont : Continuous (quad Δ) := by
    have heq : quad Δ = fun x : Vec h => ∑ i : Fin h, ∑ j : Fin h, Δ i j * (x i * x j) := by
      ext x
      simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (x _)]
    rw [heq]
    fun_prop
  have hw_cont : Continuous w := hquad_cont.sub continuous_const
  have hw2_int : IntegrableOn (fun x => w x ^ 2) Q volume :=
    (hw_cont.pow 2).continuousOn.integrableOn_compact hQ.compact
  have hind_int : IntegrableOn (B.indicator (fun _ : Vec h => 1 / S)) Q volume :=
    (integrableOn_const hQ.compact.measure_lt_top.ne).indicator hB_meas
  have h1_int : IntegrableOn (fun _ : Vec h => (1 : ℝ)) Q volume :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have hu_int : IntegrableOn u Q volume := hind_int.sub h1_int
  have hu2_eq : (fun x => u x ^ 2) =
      fun x => B.indicator (fun _ => (1 / S - 1) ^ 2 - 1) x + 1 := by
    ext x
    by_cases hx : x ∈ B <;> simp [u, hx]
  have hu2_int : IntegrableOn (fun x => u x ^ 2) Q volume := by
    rw [hu2_eq]
    exact ((integrableOn_const hQ.compact.measure_lt_top.ne).indicator hB_meas).add h1_int
  have huw_eq : (fun x => u x * w x) =
      fun x => B.indicator (fun y => (1 / S) * w y) x - w x := by
    ext x
    by_cases hx : x ∈ B <;> simp [u, hx, sub_mul]
  have hw_int : IntegrableOn w Q volume :=
    hw_cont.continuousOn.integrableOn_compact hQ.compact
  have huw_int : IntegrableOn (fun x => u x * w x) Q volume := by
    rw [huw_eq]
    exact ((hw_int.const_mul (1 / S)).indicator hB_meas).sub hw_int
  -- Evaluate `avg Q (u²)` = `1 / S - 1 ≤ exp L - 1`
  have havg_u2 : avg Q (fun x => u x ^ 2) = 1 / S - 1 := by
    rw [hu2_eq, Chord.Forward.avg_add
      ((integrableOn_const hQ.compact.measure_lt_top.ne).indicator hB_meas) h1_int,
      Chord.Forward.avg_const hQ]
    unfold avg
    rw [setIntegral_indicator hB_meas, inter_eq_right.mpr hB_sub,
      setIntegral_const, smul_eq_mul]
    have hS_def : volume.real B / volume.real Q = S := rfl
    calc
      volume.real B * ((1 / S - 1) ^ 2 - 1) / volume.real Q + 1
        = S * ((1 / S - 1) ^ 2 - 1) + 1 := by
          rw [mul_div_right_comm, hS_def]
      _ = 1 / S - 1 := by field_simp; ring
  have hinvS_le : 1 / S - 1 ≤ Real.exp L - 1 := by
    have hlog : -L ≤ Real.log S := neg_le.mp hV
    have hexp : Real.exp (-L) ≤ S := by
      simpa [Real.exp_log hS_pos] using Real.exp_le_exp.mpr hlog
    have hinv : 1 / S ≤ 1 / Real.exp (-L) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hexp
    rw [one_div (Real.exp (-L)), Real.exp_neg, inv_inv] at hinv
    linarith
  -- Evaluate `avg Q (w²)` = `variance Q (quad Δ) ≤ 5.49 * tr(Δ²)`
  have havg_w2 : avg Q (fun x => w x ^ 2) = variance Q (quad Δ) := by
    have hq2_int : IntegrableOn (fun x => quad Δ x ^ 2) Q volume :=
      (hquad_cont.pow 2).continuousOn.integrableOn_compact hQ.compact
    have hq1_int : IntegrableOn (fun x => 2 * Δ.trace * quad Δ x) Q volume :=
      (continuous_const.mul hquad_cont).continuousOn.integrableOn_compact hQ.compact
    have hc_int : IntegrableOn (fun _ : Vec h => Δ.trace ^ 2) Q volume :=
      integrableOn_const hQ.compact.measure_lt_top.ne
    have hq21_int : IntegrableOn (fun x => quad Δ x ^ 2 - 2 * Δ.trace * quad Δ x) Q volume :=
      hq2_int.sub hq1_int
    have hexp_w2 : (fun x => w x ^ 2) =
        fun x => (quad Δ x ^ 2 - 2 * Δ.trace * quad Δ x) + Δ.trace ^ 2 := by
      ext x
      dsimp [w]
      ring
    rw [hexp_w2, Chord.Forward.avg_add hq21_int hc_int,
      Chord.Forward.avg_sub hq2_int hq1_int, Chord.Forward.avg_mul,
      Chord.Forward.avg_const hQ, GammaDilation.mean hQ hi Δ]
    unfold variance
    rw [GammaDilation.mean hQ hi Δ]
    ring
  have hvar_Δ : variance Q (quad Δ) ≤ 5.49 * (Δ * Δ).trace := by
    have huv := uniform_variance hp hh hQ hi Δ hΔ_symm
    have hq_le1 : High.q h ≤ 1 := by
      have hq := High.q_le (Nat.cast_nonneg h)
      have hD : 0 ≤ High.D h := by unfold High.D; positivity
      linarith
    have hK_le : High.K h ≤ 5.49 := by
      unfold High.K
      nlinarith
    have hμ_nn : 0 ≤ High.μ h := by unfold High.μ; linarith
    have htr_nn : 0 ≤ (Δ * Δ).trace := by
      rw [symm_trace_mul_self hΔ_symm]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      variance Q (quad Δ)
        ≤ High.K h * (Δ * Δ).trace - High.μ h * Δ.trace ^ 2 := huv
      _ ≤ High.K h * (Δ * Δ).trace :=
          sub_le_self _ (mul_nonneg hμ_nn (sq_nonneg _))
      _ ≤ 5.49 * (Δ * Δ).trace := mul_le_mul_of_nonneg_right hK_le htr_nn
  -- Evaluate `avg Q (u * w)` = `tr(Δ²)`
  have havg_B_quad : avg B (quad Δ) = (Δ * C).trace := by
    have hsum_fn : quad Δ = fun x : Vec h => ∑ i : Fin h, ∑ j : Fin h, Δ i j * (x i * x j) := by
      ext x
      simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (x _)]
    have hint_ij : ∀ i j : Fin h,
        IntegrableOn (fun x : Vec h => Δ i j * (x i * x j)) B volume := fun i j =>
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact hB_body.compact
    have hint_i : ∀ i : Fin h,
        IntegrableOn (fun x : Vec h => ∑ j : Fin h, Δ i j * (x i * x j)) B volume := fun i =>
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact hB_body.compact
    rw [hsum_fn]
    unfold avg
    rw [integral_finsetSum _ (fun i _ => hint_i i), Finset.sum_div]
    have hinner : ∀ i : Fin h,
        (∫ x in B, ∑ j : Fin h, Δ i j * (x i * x j)) / volume.real B =
          ∑ j : Fin h, Δ i j * C j i := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hint_ij i j), Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, mul_div_assoc]
      have hsym : (∫ x in B, x i * x j) / volume.real B = C j i := by
        change cov B i j = C j i
        exact (cov_isSymm B).apply j i
      rw [hsym]
    simp_rw [hinner]
    rfl
  have havg_uw : avg Q (fun x => u x * w x) = (Δ * Δ).trace := by
    rw [huw_eq, Chord.Forward.avg_sub
      ((hw_int.const_mul (1 / S)).indicator hB_meas) hw_int]
    have havg_w_Q : avg Q w = 0 := by
      dsimp [w]
      rw [Chord.Forward.avg_sub
        (hquad_cont.continuousOn.integrableOn_compact hQ.compact)
        (integrableOn_const hQ.compact.measure_lt_top.ne),
        GammaDilation.mean hQ hi Δ, Chord.Forward.avg_const hQ, sub_self]
    have havg_ind : avg Q (B.indicator (fun y => (1 / S) * w y)) = avg B w := by
      unfold avg
      rw [setIntegral_indicator hB_meas, inter_eq_right.mpr hB_sub, integral_const_mul]
      have hS_eq : S = volume.real B / volume.real Q := rfl
      rw [hS_eq]
      field_simp
    have havg_w_B : avg B w = (Δ * C).trace - Δ.trace := by
      dsimp [w]
      rw [Chord.Forward.avg_sub
        (hquad_cont.continuousOn.integrableOn_compact hB_body.compact)
        (integrableOn_const hB_body.compact.measure_lt_top.ne),
        havg_B_quad, Chord.Forward.avg_const hB_body]
    rw [havg_ind, havg_w_Q, sub_zero, havg_w_B]
    have hmul : Δ * Δ = Δ * C - Δ := by
      dsimp [Δ]
      rw [mul_sub, mul_one]
    rw [hmul, Matrix.trace_sub (Δ * C) Δ]
  -- Combine via Cauchy–Schwarz on `Q`
  have hcs := avg_mul_sq_le hQ hu2_int hw2_int huw_int
  rw [havg_uw, havg_u2, havg_w2] at hcs
  have htr_nn : 0 ≤ (Δ * Δ).trace := by
    rw [symm_trace_mul_self hΔ_symm]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinvS_nn : 0 ≤ 1 / S - 1 := by
    have hSle1 : S ≤ 1 := by
      dsimp [S, bodySurvival]
      rw [div_le_one hQ_pos]
      exact measureReal_mono hB_sub hQ.compact.measure_lt_top.ne
    have h1le : 1 ≤ 1 / S := (one_le_div hS_pos).mpr hSle1
    linarith
  have hsq_le : ((Δ * Δ).trace) ^ 2 ≤ cL L ^ 2 * (Δ * Δ).trace := by
    calc
      ((Δ * Δ).trace) ^ 2 ≤ (1 / S - 1) * variance Q (quad Δ) := hcs
      _ ≤ (1 / S - 1) * (5.49 * (Δ * Δ).trace) :=
          mul_le_mul_of_nonneg_left hvar_Δ hinvS_nn
      _ ≤ (Real.exp L - 1) * (5.49 * (Δ * Δ).trace) :=
          mul_le_mul_of_nonneg_right hinvS_le (by positivity)
      _ = (5.49 * (Real.exp L - 1)) * (Δ * Δ).trace := by ring
      _ = cL L ^ 2 * (Δ * Δ).trace := by rw [cL_sq hL]
  have hfrob : (Δ * Δ).trace ≤ cL L ^ 2 := by
    rcases eq_or_lt_of_le htr_nn with hzero | hpos
    · rw [← hzero]
      exact sq_nonneg _
    · exact le_of_mul_le_mul_right (by rwa [sq] at hsq_le) hpos
  exact ⟨hfrob, trace_le_of_frob (cov_isSymm B) (cL_nonneg L) hfrob⟩

end LayerAndMoments

/-! ## Final asymptotic via `h → ∞`, `L → ∞` and deduction of `Stationary.Weighted` -/

section Asymptotic

/-- The finite-`(h, L)` scaled upper bound `(b / √h) (√(2/5) + 2(1 + c_L / √h) / b + 2 e^{-L/2})`
obtained after multiplying the `[0, M]` layer integral bound by `b / √h`. -/
def scaledBound (h L : ℝ) : ℝ :=
  (bParam h L / Real.sqrt h) *
    (Real.sqrt (2 / 5) + 2 * (1 + cL L / Real.sqrt h) / bParam h L + 2 * Real.exp (-L / 2))

/-- The unscaled finite-`(h, L)` upper bound on `h - 𝔼[f(X)|X|²]`. -/
def unscaledBound (h L : ℝ) : ℝ :=
  bParam h L * (Real.sqrt (2 / 5) + 2 * Real.exp (-L / 2)) + 2 * (1 + cL L / Real.sqrt h)

/-- Limit of `scaledBound h L` as `h → ∞` at fixed truncation level `L`. -/
def limitAtCutoff (L : ℝ) : ℝ :=
  Real.sqrt 0.596 + 2 * Real.sqrt 1.49 * Real.exp (-L / 2)

/-- The asymptotic constant identity `√1.49 * √(2/5) = √0.596` (`1.49 * 2/5 = 0.596`). -/
theorem asymptotic_constant_eq :
    Real.sqrt 1.49 * Real.sqrt (2 / 5) = Real.sqrt 0.596 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1.49)]
  norm_num

theorem unscaledBound_eq {h L : ℝ} (hh : 0 < h) :
    bParam h L *
      (Real.sqrt (2 / 5) + 2 * (1 + cL L / Real.sqrt h) / bParam h L +
        2 * Real.exp (-L / 2)) = unscaledBound h L ∧
      unscaledBound h L = scaledBound h L * Real.sqrt h := by
  have hb : 0 < bParam h L := bParam_pos hh.le
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  dsimp [unscaledBound, scaledBound]
  constructor <;> field_simp <;> ring

/-- At fixed `L`, `b(h, L) / √h → √1.49` as `h → ∞`. -/
theorem tendsto_bParam_div_sqrt (L : ℝ) :
    Tendsto (fun h : ℝ => bParam h L / Real.sqrt h) atTop (𝓝 (Real.sqrt 1.49)) := by
  have hinv : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsinv : Tendsto (fun h : ℝ => (Real.sqrt h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  let g : ℝ → ℝ := fun h =>
    1.49 + 2.98 * cL L * (Real.sqrt h)⁻¹ + (1 + 5.49 * cL L ^ 2) * h⁻¹
  have hg : Tendsto g atTop (𝓝 1.49) := by
    have h1 : Tendsto g atTop
        (𝓝 (1.49 + 2.98 * cL L * 0 + (1 + 5.49 * cL L ^ 2) * 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hsinv)).add
        (tendsto_const_nhds.mul hinv)
    simpa using h1
  have hsqrt_g : Tendsto (fun h => Real.sqrt (g h)) atTop (𝓝 (Real.sqrt 1.49)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hg
  refine hsqrt_g.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hrad_nn : 0 ≤ 1 + 1.49 * h + 2.98 * cL L * Real.sqrt h + 5.49 * cL L ^ 2 := by
    have hc := cL_nonneg L
    positivity
  dsimp [bParam]
  rw [← Real.sqrt_div hrad_nn]
  congr 1
  dsimp [g]
  simp only [inv_eq_one_div]
  field_simp
  calc
    (1.49 * Real.sqrt h + 2.98 * cL L) * h + Real.sqrt h * (1 + cL L ^ 2 * 5.49)
      = Real.sqrt h * (1 + 1.49 * h + cL L ^ 2 * 5.49) + 2.98 * cL L * h := by ring
    _ = Real.sqrt h * (1 + 1.49 * h + cL L ^ 2 * 5.49) +
          2.98 * cL L * (Real.sqrt h * Real.sqrt h) := by rw [hsq]
    _ = Real.sqrt h * (1 + 1.49 * h + 2.98 * cL L * Real.sqrt h + cL L ^ 2 * 5.49) := by ring

/-- First limit (`h → ∞` at fixed `L`):
`scaledBound h L → √1.49 * (√(2/5) + 2 e^{-L/2}) = √0.596 + 2 √1.49 e^{-L/2}`. -/
theorem tendsto_scaledBound_atTop (L : ℝ) :
    Tendsto (fun h : ℝ => scaledBound h L) atTop (𝓝 (limitAtCutoff L)) := by
  have hsinv : Tendsto (fun h : ℝ => (Real.sqrt h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  let φ : ℝ → ℝ := fun h =>
    (bParam h L / Real.sqrt h) * (Real.sqrt (2 / 5) + 2 * Real.exp (-L / 2)) +
      2 * (1 + cL L * (Real.sqrt h)⁻¹) * (Real.sqrt h)⁻¹
  have hφ : Tendsto φ atTop (𝓝 (limitAtCutoff L)) := by
    have h1 : Tendsto φ atTop
        (𝓝 (Real.sqrt 1.49 * (Real.sqrt (2 / 5) + 2 * Real.exp (-L / 2)) +
          2 * (1 + cL L * 0) * 0)) :=
      ((tendsto_bParam_div_sqrt L).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_const_nhds.mul hsinv))).mul hsinv)
    have hlim_eq :
        Real.sqrt 1.49 * (Real.sqrt (2 / 5) + 2 * Real.exp (-L / 2)) +
          2 * (1 + cL L * 0) * 0 = limitAtCutoff L := by
      dsimp [limitAtCutoff]
      rw [← asymptotic_constant_eq]
      ring
    rwa [hlim_eq] at h1
  refine hφ.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hb : 0 < bParam h L := bParam_pos hh.le
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  dsimp [φ, scaledBound]
  simp only [inv_eq_one_div]
  field_simp
  ring

/-- Second limit (`L → ∞`): `limitAtCutoff L → √0.596`. -/
theorem tendsto_limitAtCutoff_atTop :
    Tendsto limitAtCutoff atTop (𝓝 (Real.sqrt 0.596)) := by
  have hexp : Tendsto (fun L : ℝ => Real.exp (-L / 2)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun L : ℝ => L * (1 / 2)) atTop atTop :=
      tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
    have hinv : Tendsto (fun L : ℝ => (Real.exp (L * (1 / 2)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hhalf)
    refine hinv.congr fun L => ?_
    rw [← Real.exp_neg]
    congr 1
    ring
  have hlim : Tendsto limitAtCutoff atTop
      (𝓝 (Real.sqrt 0.596 + 2 * Real.sqrt 1.49 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  simpa using hlim

/-- Combining `L → ∞` then `h → ∞`: for every `ε > 0`, there exists `L > 0` such that
for all sufficiently large `h : ℕ`, `1 ≤ h` and `scaledBound h L ≤ √0.596 + ε`. -/
theorem exists_cutoff_eventually_scaledBound_le {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ h : ℕ in atTop,
      1 ≤ h ∧ scaledBound (h : ℝ) L ≤ Real.sqrt 0.596 + ε := by
  have hlt : Real.sqrt 0.596 < Real.sqrt 0.596 + ε := lt_add_of_pos_right _ hε
  have hevL : ∀ᶠ L : ℝ in atTop,
      limitAtCutoff L < Real.sqrt 0.596 + ε ∧ 0 < L :=
    (tendsto_limitAtCutoff_atTop.eventually (gt_mem_nhds hlt)).and
      (eventually_gt_atTop 0)
  obtain ⟨L, hL_lim, hL_pos⟩ := hevL.exists
  have htend_nat : Tendsto (fun h : ℕ => scaledBound (h : ℝ) L) atTop
      (𝓝 (limitAtCutoff L)) :=
    (tendsto_scaledBound_atTop L).comp tendsto_natCast_atTop_atTop
  refine ⟨L, hL_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    htend_nat.eventually (gt_mem_nhds hL_lim)] with h hh hbound
  exact ⟨hh, hbound.le⟩

/-- Purely analytic double-limit deduction: any family of quantities `D h i` bounded for every
`1 ≤ h` and `0 < L` by `b(h, L) * (√(2/5) + 2(1 + c_L / √h) / b(h, L) + 2 e^{-L/2})`
is eventually bounded uniformly in `i` by `(√0.596 + ε) √h`. -/
theorem eventually_le_asymptotic_of_forall_cutoff
    {α : ℕ → Type*} {D : ∀ h, α h → ℝ}
    (hD : ∀ (h : ℕ), 1 ≤ h → ∀ (L : ℝ), 0 < L → ∀ i : α h,
      D h i ≤ bParam (h : ℝ) L *
        (Real.sqrt (2 / 5) + 2 * (1 + cL L / Real.sqrt (h : ℝ)) / bParam (h : ℝ) L +
          2 * Real.exp (-L / 2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ i : α h,
      D h i ≤ (Real.sqrt 0.596 + ε) * Real.sqrt (h : ℝ) := by
  intro ε hε
  obtain ⟨L, hL_pos, hev⟩ := exists_cutoff_eventually_scaledBound_le hε
  filter_upwards [hev] with h ⟨hh, hscale⟩ i
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast Nat.zero_lt_of_lt hh
  obtain ⟨heq1, heq2⟩ := unscaledBound_eq (L := L) hh_pos
  calc
    D h i ≤ unscaledBound (h : ℝ) L := (hD h hh L hL_pos i).trans_eq heq1
    _ = scaledBound (h : ℝ) L * Real.sqrt (h : ℝ) := heq2
    _ ≤ (Real.sqrt 0.596 + ε) * Real.sqrt (h : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)

/-- Explicit upstream hypothesis capturing the remaining Section 3 step before integration:
on the initial interval `(0, T)` where `V ≤ L` (`T = cutoff L`), the conditional mean
`m(t) = 𝔼[Y | X ∈ B_t]` is locally absolutely continuous on compact interior subintervals,
and the integrated weighted speed `∫_0^T S v` is at most `√(2/5)`. -/
def BulkSpeedBound : Prop :=
  ∀ {h : ℕ}, 1 ≤ h → ∀ {Q : Set (Vec h)} (hQ : Body Q), cov Q = 1 →
    ∀ {f : Vec h → ℝ} (hc : ConcaveOn ℝ Q f) (hf0 : ∀ x ∈ Q, 0 ≤ f x)
      (heven : ∀ x ∈ Q, f (-x) = f x) (havg : avg Q f = 1)
      {L : ℝ}, 0 < L →
      let S := bodySurvival Q f
      let M := f 0
      let hprof := survivalProfile_bodySurvival hQ hc hf0 heven
        (lt_of_lt_of_le zero_lt_one (one_le_at_zero hQ hc hf0 heven havg))
      let T := hprof.cutoff L
      let b := bParam (h : ℝ) L
      let m := condMean Q f b
      let v := fun t => speed (residual S M t / S t) (deriv m t)
        (2 * hazard S t * (cov (superlevelBody Q f t)).trace / ((h : ℝ) * b))
      (∀ a u, 0 < a → a ≤ u → u < T → AbsolutelyContinuousOnInterval m a u) ∧
      IntervalIntegrable (fun t => S t * v t) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, S t * v t ≤ Real.sqrt (2 / 5)

/-- Explicit non-asymptotic bound on `h - 𝔼[f(X)|X|²]` at fixed `(h, L)` (`1 ≤ h`, `0 < L`),
assembling layer integration, conditional covariance Frobenius/trace bounds, `m(0) = 0` and
continuity at `0`, the bulk integral inequality, Cauchy–Schwarz, and submultiplicative tail
integration. -/
theorem dim_sub_avg_mul_normSq_le_scaledBound
    (hp : Inputs.QuadraticVariance) (hbulk : BulkSpeedBound)
    {h : ℕ} (hh : 1 ≤ h) {Q : Set (Vec h)} (hQ : Body Q) (hi : cov Q = 1)
    {f : Vec h → ℝ} (hc : ConcaveOn ℝ Q f) (hf0 : ∀ x ∈ Q, 0 ≤ f x)
    (heven : ∀ x ∈ Q, f (-x) = f x) (havg : avg Q f = 1)
    {L : ℝ} (hL : 0 < L) :
    (h : ℝ) - avg Q (fun x => f x * normSq x) ≤
      scaledBound (h : ℝ) L * Real.sqrt (h : ℝ) := by
  let S := bodySurvival Q f
  let M := f 0
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (one_le_at_zero hQ hc hf0 heven havg)
  let hprof : SurvivalProfile S M :=
    survivalProfile_bodySurvival hQ hc hf0 heven hM_pos
  let T := hprof.cutoff L
  let b := bParam (h : ℝ) L
  let m := condMean Q f b
  let trC : ℝ → ℝ := fun t => (cov (superlevelBody Q f t)).trace
  let v : ℝ → ℝ := fun t =>
    speed (residual S M t / S t) (deriv m t) (2 * hazard S t * trC t / ((h : ℝ) * b))
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast Nat.zero_lt_of_lt hh
  have hb_pos : 0 < b := bParam_pos hh_pos.le
  have hnorm : ∫ t in (0 : ℝ)..M, S t ≤ 1 := by
    rw [integral_bodySurvival_eq_avg hQ hc hf0 heven, havg]
  obtain ⟨hSm_int, _⟩ := layer_integral_condMean hQ hc hf0 heven b
  have hm0 : Tendsto m (𝓝[>] 0) (𝓝 0) :=
    tendsto_condMean_nhdsGT_zero hp hh hQ hi hc hf0 heven hM_pos
  have hcs : ∀ᵐ t ∂volume, t ∈ Ioo T M → |S t * m t| ≤ Real.sqrt (S t) :=
    Eventually.of_forall fun t _ =>
      abs_bodySurvival_mul_condMean_le_sqrt hp hh hQ hi f t
  have htr : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → trC t ≤ (h : ℝ) + cL L * Real.sqrt (h : ℝ) := by
    refine Eventually.of_forall fun t ht => ?_
    have htM : t < M := ht.2.trans_le (hprof.cutoff_le hL.le)
    have hV : -Real.log (S t) ≤ L :=
      hprof.neg_log_le_of_lt_cutoff hL ht.1.le ht.2
    exact (cov_superlevelBody_frob_and_trace_le hp hL.le hh hQ hi hc heven htM hV).2
  obtain ⟨hm_ac, hSv_int, hSv_le⟩ := hbulk hh hQ hi hc hf0 heven havg hL
  have hint_bound := full_survival_integral_bound
    (S := S) (m := m) (trC := trC) (v := v)
    hprof hnorm hL hh_pos hb_pos htr
    (Eventually.of_forall fun _ _ => le_rfl)
    hSm_int hcs hm0 hm_ac hSv_int hSv_le
  rw [dim_sub_avg_mul_normSq hQ hc hf0 heven havg hb_pos.ne']
  have hmul_b := mul_le_mul_of_nonneg_left hint_bound hb_pos.le
  obtain ⟨heq1, heq2⟩ := unscaledBound_eq (L := L) hh_pos
  exact hmul_b.trans_eq (heq1.trans heq2)

/-- Deduction of Proposition 3.1 (`Stationary.Weighted`) from `Inputs.QuadraticVariance`
and the explicit upstream bulk speed bound `BulkSpeedBound`. -/
theorem weighted_of_bulkSpeedBound
    (hp : Inputs.QuadraticVariance) (hbulk : BulkSpeedBound) :
    Stationary.Weighted := by
  intro ε hε
  obtain ⟨L, hL_pos, hev⟩ := exists_cutoff_eventually_scaledBound_le hε
  filter_upwards [hev] with h ⟨hh, hscale⟩ Q hQ hi f hc hf0 heven havg
  calc
    (h : ℝ) - avg Q (fun x => f x * normSq x)
      ≤ scaledBound (h : ℝ) L * Real.sqrt (h : ℝ) :=
        dim_sub_avg_mul_normSq_le_scaledBound hp hbulk hh hQ hi hc hf0 heven havg hL_pos
    _ ≤ (Real.sqrt 0.596 + ε) * Real.sqrt (h : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)

end Asymptotic

end Stationary.Tail
