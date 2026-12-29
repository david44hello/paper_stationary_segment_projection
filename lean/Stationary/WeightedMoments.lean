-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.Definitions
public import Segments.Gamma
public import Segments.Residual

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
open Segments.Chord.Forward Segments.Chord.Stats
namespace Stationary.Weight

variable {h : ℕ} {Q B : Set (Vec h)}

theorem cont_normSq : Continuous (normSq : Vec h → ℝ) :=
  continuous_id.dotProduct continuous_id

theorem cont_quad (N : Mat h) : Continuous (quad N) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop

theorem avg_shift_sq (hQ : Body Q) {f : Vec h → ℝ} (hf : Continuous f) (a : ℝ) :
    avg Q (fun x => (f x - a) ^ 2) = variance Q f + (avg Q f - a) ^ 2 := by
  have hi : IntegrableOn (fun x => f x ^ 2) Q := (hf.pow 2).continuousOn.integrableOn_compact hQ.compact
  have hj : IntegrableOn (fun x => 2 * a * f x) Q :=
    (hf.continuousOn.integrableOn_compact hQ.compact).const_mul _
  have hk : IntegrableOn (fun _ : Vec h => a ^ 2) Q := integrableOn_const hQ.compact.measure_lt_top.ne
  have he (x : Vec h) : (f x - a) ^ 2 = (f x ^ 2 - 2 * a * f x) + a ^ 2 := by ring
  simp_rw [he]
  rw [avg_add (show IntegrableOn (fun x => f x ^ 2 - 2 * a * f x) Q from hi.sub hj) hk,
    avg_sub hi hj, avg_mul, avg_const hQ, variance]
  ring

theorem variance_nonneg (hQ : Body Q) {f : Vec h → ℝ} (hf : Continuous f) :
    0 ≤ variance Q f := by
  have h := average_nonneg hQ (f := fun x => (f x - avg Q f) ^ 2) (fun _ _ => sq_nonneg _)
  simpa only [avg_shift_sq hQ hf, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero] using h

theorem variance_normSq_pos (hh : 1 ≤ h) (hQ : Body Q) :
    0 < variance Q normSq := by
  let : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hm : 0 < avg Q normSq := by rw [avg_norm hQ]; exact hQ.cov_posDef.trace_pos
  let g := fun x : Vec h => (normSq x - avg Q normSq) ^ 2
  have hg : Continuous g := (cont_normSq.sub continuous_const).pow 2
  have hp : 0 < g 0 := by
    simp only [g, normSq, zero_dotProduct, zero_sub, neg_sq]
    exact sq_pos_of_pos hm
  have hpos : 0 < avg Q g := by
    refine div_pos ?_ hQ.vol_pos
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (hg.continuousOn.integrableOn_compact hQ.compact)).mpr
    apply volume.measure_pos_of_mem_nhds (x := 0)
    exact inter_mem (hg.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp.ne'))
      (GammaDilation.origin hQ)
  simpa only [g, avg_shift_sq hQ cont_normSq, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    add_zero] using hpos

/-- Restricting a square to a nested body and optimizing its center. -/
theorem nested_variance (hQ : Body Q) (hB : Body B) (hsub : B ⊆ Q)
    {f : Vec h → ℝ} (hf : Continuous f) :
    let w := volume.real B / volume.real Q
    (1 - w) * (variance Q f - w * variance B f) ≥ w * (avg B f - avg Q f) ^ 2 ∧
      w * variance B f ≤ variance Q f := by
  let w := volume.real B / volume.real Q
  have hw : 0 < w := div_pos hB.vol_pos hQ.vol_pos
  have hcmp (a : ℝ) :
      w * (variance B f + (avg B f - a) ^ 2) ≤ variance Q f + (avg Q f - a) ^ 2 := by
    rw [← avg_shift_sq hB hf, ← avg_shift_sq hQ hf, avg, avg]
    have he (v : ℝ) : w * (v / volume.real B) = v / volume.real Q := by
      have := hB.vol_pos
      have := hQ.vol_pos
      unfold w
      field_simp
    rw [he]
    apply div_le_div_of_nonneg_right _ hQ.vol_pos.le
    exact setIntegral_mono_set (((hf.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      hQ.compact) (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallySubset
  have hpoly (z : ℝ) :
      0 ≤ (1 - w) * (z * z) + (-2 * w * (avg B f - avg Q f)) * z +
        (variance Q f - w * variance B f - w * (avg B f - avg Q f) ^ 2) := by
    linarith only [hcmp (avg Q f - z)]
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  change (1 - w) * _ ≥ w * _ ∧ w * _ ≤ _
  constructor
  · linarith only [hd]
  · linarith only [hcmp (avg Q f), mul_nonneg hw.le (sq_nonneg (avg B f - avg Q f))]

theorem avg_quad (hQ : Body Q) (N : Mat h) : avg Q (quad N) = (N * cov Q).trace := by
  have he (x : Vec h) : quad N x = ∑ i, ∑ j, N i j * (x j * x i) := by
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ha (g : Fin h → Vec h → ℝ) (hg : ∀ i, Continuous (g i)) :
      avg Q (fun x => ∑ i, g i x) = ∑ i, avg Q (g i) := by
    unfold avg
    rw [integral_finsetSum _ (fun i _ => (hg i).continuousOn.integrableOn_compact hQ.compact),
      Finset.sum_div]
  rw [funext he, ha (fun i x => ∑ j, N i j * (x j * x i)) (by intros; fun_prop)]
  change _ = ∑ i, (N * cov Q) i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha (fun j x => N i j * (x j * x i)) (by intros; fun_prop)]
  simp only [avg_mul, Matrix.mul_apply, cov, Matrix.of_apply]

theorem quadratic_variance (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (hQ : Body Q) (hi : cov Q = 1) {N : Mat h} (hN : N.IsSymm) :
    variance Q (quad N) ≤ 5.49 * (N * N).trace := by
  have h₀ : 0 ≤ (h : ℝ) := by positivity
  have hq : High.q h ≤ 1 := (High.q_le h₀).trans (sub_le_self _ (by unfold High.D; positivity))
  have hμ : 0 ≤ High.μ h := sub_nonneg.mpr hq
  have hK : High.K h ≤ 5.49 := by unfold High.K; linarith
  have htr : 0 ≤ (N * N).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [show N j i = N i j from congrArg (fun A => A i j) hN]
    exact mul_self_nonneg _
  exact (uniform_variance var hh hQ hi N hN).trans
    ((sub_le_self _ (mul_nonneg hμ (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right hK htr))


/-- Change of a conditional mean under restriction to a nested body. -/
theorem mean_change (hQ : Body Q) (hB : Body B) (hsub : B ⊆ Q)
    {f : Vec h → ℝ} (hf : Continuous f) :
    let w := volume.real B / volume.real Q
    w * (avg B f - avg Q f) ^ 2 ≤ (1 - w) * variance Q f := by
  have hw := div_pos hB.vol_pos hQ.vol_pos
  have hw' := (div_le_one hQ.vol_pos).mpr (measureReal_mono hsub hQ.compact.measure_lt_top.ne)
  exact (nested_variance hQ hB hsub hf).1.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hw.le (variance_nonneg hB hf)))
      (sub_nonneg.mpr hw'))

theorem quad_change (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (hQ : Body Q) (hi : cov Q = 1) (hB : Body B) (hsub : B ⊆ Q)
    {L : ℝ} (hL : 0 ≤ L) (hw : Real.exp (-L) ≤ volume.real B / volume.real Q)
    {N : Mat h} (hN : N.IsSymm) :
    (N * (cov B - 1)).trace ^ 2 ≤ (5.49 * (Real.exp L - 1)) * (N * N).trace := by
  have h := mean_change hQ hB hsub (cont_quad N)
  dsimp only at h
  rw [avg_quad hB, GammaDilation.mean hQ hi] at h
  have hl := mul_le_mul_of_nonneg_right hw
    (add_nonneg (sq_nonneg ((N * cov B).trace - N.trace)) (variance_nonneg hQ (cont_quad N)))
  have h₁ : Real.exp (-L) * (((N * cov B).trace - N.trace) ^ 2 + variance Q (quad N)) ≤
      variance Q (quad N) := by linarith only [h, hl]
  rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)] at h₁
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have he : 0 ≤ Real.exp L - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hL)
  linarith only [h₁, mul_le_mul_of_nonneg_left (quadratic_variance var hh hQ hi hN) he]

def radius (L : ℝ) := Real.sqrt (5.49 * (Real.exp L - 1))

theorem radius_nonneg (L : ℝ) : 0 ≤ radius L := Real.sqrt_nonneg _

theorem radius_sq {L : ℝ} (hL : 0 ≤ L) : radius L ^ 2 = 5.49 * (Real.exp L - 1) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hL)))

/-- The Frobenius norm and trace bounds on the initial interval. -/
theorem covariance_control (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (hQ : Body Q) (hi : cov Q = 1) (hB : Body B) (hsub : B ⊆ Q)
    {L : ℝ} (hL : 0 ≤ L) (hw : Real.exp (-L) ≤ volume.real B / volume.real Q) :
    ((cov B - 1) * (cov B - 1)).trace ≤ radius L ^ 2 ∧
      (cov B).trace ≤ h + radius L * Real.sqrt h := by
  have hs : (cov B - 1).IsSymm :=
    (hB.cov_posDef.isHermitian.sub Matrix.isHermitian_one).isSymm
  have h₁ := quad_change var hh hQ hi hB hsub hL hw hs
  have h₂ := quad_change var hh hQ hi hB hsub hL hw (N := 1) Matrix.isSymm_one
  rw [← radius_sq hL] at h₁ h₂
  constructor
  · nlinarith only [h₁, sq_nonneg (radius L)]
  · rw [Matrix.one_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h₂
    apply sub_le_iff_le_add'.mp
    apply le_of_sq_le_sq _ (mul_nonneg (radius_nonneg _) (Real.sqrt_nonneg _))
    rwa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (h : ℝ))]

def scaleSq (n L : ℝ) :=
  1.49 * n + 2.98 * radius L * Real.sqrt n + 5.49 * radius L ^ 2 + 1

theorem scaleSq_pos {n : ℝ} (hn : 0 ≤ n) (L : ℝ) : 0 < scaleSq n L := by
  have := radius_nonneg L
  unfold scaleSq
  positivity

theorem trace_budget (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (hQ : Body Q) (hi : cov Q = 1) (hB : Body B) (hsub : B ⊆ Q)
    {L : ℝ} (hL : 0 ≤ L) (hw : Real.exp (-L) ≤ volume.real B / volume.real Q) :
    5.49 * (cov B * cov B).trace - 4 * (cov B).trace ^ 2 / h ≤ scaleSq h L - 1 := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  obtain ⟨h₁, h₂⟩ := covariance_control var hh hQ hi hB hsub hL hw
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h₁
  have h₃ : 8 * (cov B).trace - 4 * h ≤ 4 * (cov B).trace ^ 2 / h := by
    rw [le_div_iff₀ hh']
    nlinarith only [sq_nonneg ((cov B).trace - h)]
  unfold scaleSq
  linarith only [h₁, h₂, h₃]

/-- The fixed radial random variable in the paper. -/
def radial (b : ℝ) (x : Vec h) := (normSq x - h) / b

theorem cont_radial (b : ℝ) : Continuous (radial (h := h) b) :=
  (cont_normSq.sub continuous_const).div_const b

theorem mean_radial (hB : Body B) (b : ℝ) :
    avg B (radial b) = ((cov B).trace - h) / b := by
  have hi : IntegrableOn (normSq : Vec h → ℝ) B :=
    cont_normSq.continuousOn.integrableOn_compact hB.compact
  have hj : IntegrableOn (fun _ : Vec h => (h : ℝ)) B := integrableOn_const hB.compact.measure_lt_top.ne
  have ha : avg B (radial b) = avg B (fun x => normSq x - (h : ℝ)) / b := by
    unfold radial avg
    rw [integral_div, div_right_comm]
  rw [ha, avg_sub hi hj, avg_const hB, avg_norm hB]

theorem variance_radial (hB : Body B) (b : ℝ) :
    variance B (radial b) = variance B normSq / b ^ 2 := by
  have he : avg B (fun x => radial b x ^ 2) =
      avg B (fun x => (normSq x - h) ^ 2) / b ^ 2 := by
    simp only [radial, div_pow, avg, integral_div]
    rw [div_right_comm]
  rw [variance, he, avg_shift_sq hB cont_normSq, avg_norm hB, mean_radial hB, div_pow,
    add_div, add_sub_cancel_right]

end Stationary.Weight

