-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeEvalDefs

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace Stationary.CubeEval

local notation "γ" => gaussianReal 0 1

def φ (x : ℝ) : ℝ := c * Real.exp (-x^2 / 2)

lemma c_pos : 0 < c := by
  unfold c
  positivity

lemma φ_pos (x : ℝ) : 0 < φ x := mul_pos c_pos (Real.exp_pos _)

lemma φ_eq : φ = gaussianPDFReal 0 1 := by
  funext x
  simp [φ, c, gaussianPDFReal]

lemma φ_neg (x : ℝ) : φ (-x) = φ x := by simp [φ]

lemma φ_integrable : Integrable φ := by
  rw [φ_eq]
  exact integrable_gaussianPDFReal _ _

lemma gaussian_setIntegral (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, f x ∂γ) = ∫ x in s, f x * φ x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator hs, φ_eq]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [hx, mul_comm]

lemma gaussian_int : Integrable (fun x : ℝ => x) γ :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gaussian_sq : (∫ x, x^2 ∂γ) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa using hv

lemma gaussian_sq_int : Integrable (fun x : ℝ => x^2) γ :=
  Integrable.of_integral_ne_zero (by rw [gaussian_sq]; norm_num)

lemma gaussian_reflect (f : ℝ → ℝ) :
    (∫ x in Iic 0, f x ∂γ) = ∫ x in Ioi 0, f (-x) ∂γ := by
  rw [gaussian_setIntegral _ measurableSet_Iic, gaussian_setIntegral _ measurableSet_Ioi]
  simpa only [neg_zero, φ_neg] using
    (integral_comp_neg_Ioi 0 (fun x => f x * φ x)).symm

lemma gaussian_half_eq (f : ℝ → ℝ) (hi : Integrable f γ)
    (he : ∀ x, f (-x) = f x) :
    (∫ x in Iic 0, f x ∂γ) = (∫ x, f x ∂γ) / 2 := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [gaussian_reflect] at h ⊢
  simp_rw [he] at h ⊢
  linarith

lemma gaussian_half : (∫ _ in Iic 0, (1 : ℝ) ∂γ) = 1 / 2 := by
  rw [gaussian_half_eq _ (integrable_const _) (fun _ => rfl)]
  simp

lemma gaussian_half_sq : (∫ x in Iic 0, x^2 ∂γ) = 1 / 2 := by
  rw [gaussian_half_eq _ gaussian_sq_int (fun x => neg_sq x), gaussian_sq]

lemma φ_half : (∫ x in Ioi 0, φ x) = 1 / 2 := by
  have h := gaussian_half
  rw [gaussian_reflect, gaussian_setIntegral _ measurableSet_Ioi] at h
  simpa only [one_mul] using h

lemma φ_tendsto : Tendsto φ atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -(x^2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (n := 2) (by decide)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
  unfold φ
  simpa only [Function.comp_def, neg_div, mul_zero] using
    (Real.tendsto_exp_atBot.comp h).const_mul c

lemma neg_φ_deriv (x : ℝ) : HasDerivAt (fun t => -φ t) (x * φ x) x := by
  unfold φ
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul c).neg) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

/-- The Gaussian first moment above a threshold is its density at the threshold. -/
lemma gaussian_tail_moment {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi a, x * φ x) = φ a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (fun x _ => neg_φ_deriv x)
    (fun x hx => mul_nonneg (ha.trans (mem_Ioi.mp hx).le) (φ_pos x).le) φ_tendsto.neg
  simpa using h

lemma gaussian_half_first : (∫ x in Iic 0, x ∂γ) = -c := by
  rw [gaussian_reflect, gaussian_setIntegral _ measurableSet_Ioi]
  simp_rw [neg_mul, integral_neg, gaussian_tail_moment le_rfl]
  simp [φ]

lemma integral_translate_tail (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in Ioi 0, f (x + a)) = ∫ x in Ioi a, f x := by
  have he : MeasurableEmbedding (fun x : ℝ => x + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have h := he.setIntegral_map (μ := volume) f (Ioi a)
  rw [map_add_right_eq_self, preimage_add_const_Ioi, sub_self] at h
  exact h.symm

lemma gaussian_tail_M : Real.exp 2 * (∫ x in Ioi 2, φ x) = M := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi
    φ_integrable.integrableOn (by norm_num : (0 : ℝ) ≤ 2)
  rw [φ_half] at h
  have h' : (∫ x in (0 : ℝ)..2, φ x) =
      c * ∫ x in (0 : ℝ)..2, Real.exp (-x^2 / 2) := by
    unfold φ
    rw [intervalIntegral.integral_const_mul]
  rw [h'] at h
  unfold M
  congr 1
  linarith

lemma M_nonneg : 0 ≤ M := by
  rw [← gaussian_tail_M]
  exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x => (φ_pos x).le)

lemma P_pos : 0 < P := by
  unfold P
  linarith [M_nonneg]

lemma tilt_shift (x : ℝ) : Real.exp (-(2 * x)) * φ x = Real.exp 2 * φ (x + 2) := by
  unfold φ
  rw [mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp 2), ← Real.exp_add]
  ring_nf

lemma gaussian_tilt : (∫ x in Ioi 0, Real.exp (-(2 * x)) ∂γ) = M := by
  rw [gaussian_setIntegral _ measurableSet_Ioi]
  simp_rw [tilt_shift]
  rw [integral_const_mul, integral_translate_tail 2 φ, gaussian_tail_M]

lemma gaussian_tilt_first :
    (∫ x in Ioi 0, Real.exp (-(2 * x)) * x ∂γ) = c - 2 * M := by
  have h : (∫ x in Ioi 0, Real.exp (-(2 * x)) * x ∂γ) =
      Real.exp 2 * ∫ t in Ioi 2, t * φ t - 2 * φ t := by
    rw [gaussian_setIntegral _ measurableSet_Ioi,
      ← integral_translate_tail 2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_comm (Real.exp (-(2 * x))), mul_assoc, tilt_shift]
    ring
  have ht := gaussian_tail_moment (by norm_num : (0 : ℝ) ≤ 2)
  have hi : IntegrableOn (fun x => x * φ x) (Ioi 2) :=
    Integrable.of_integral_ne_zero (by rw [ht]; exact (φ_pos _).ne')
  have h2 : Real.exp 2 * φ 2 = c := by
    rw [φ, mul_left_comm, ← Real.exp_add]
    norm_num
  rw [h, integral_sub hi ((φ_integrable.const_mul 2).integrableOn), ht, integral_const_mul,
    ← gaussian_tail_M]
  linear_combination h2

end Stationary.CubeEval
