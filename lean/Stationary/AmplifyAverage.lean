-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyDensity
public import Stationary.AmplifyMoments

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

variable {D : ℝ → Set (Vec h)} {I : Set ℝ}

theorem integrable_avg (hN : 1 ≤ N) (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) {f : Vec h → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => weight D s N y * avg (D y) f) I := by
  let i : Fin N := ⟨0, hN⟩
  exact (integrate_conditionally hI hg s N (fun x => f (blocks x i))
    (hf.comp (continuous_block i)) (fun y => avg (D y) f)
    (fun y hy => one_block (hb y hy) i f)).1

/-- Works also for N = 1, when there are no distinct pairs of blocks. -/
theorem integrable_mean_sq (hN : 1 ≤ N) (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) {f : Vec h → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => weight D s N y * (avg (D y) f)^2) I := by
  have hw := (marginal_mass hI hg hb s N).1
  have hi := integrable_avg hN hI hg hb s hf
  have hm : AEMeasurable (fun y => avg (D y) f) (volume.restrict I) := by
    apply (hi.1.aemeasurable.div hw.1.aemeasurable).congr
    filter_upwards [ae_restrict_mem hI.measurableSet] with y hy
    exact mul_div_cancel_left₀ _ (weight_pos (hb y hy) s N).ne'
  have hi2 := integrable_avg hN hI hg hb s (hf.pow 2)
  refine Integrable.mono' hi2 (hw.1.aemeasurable.mul (hm.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hI.measurableSet] with y hy
  have hw' := (weight_pos (hb y hy) s N).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw' (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (avg_sq_le (hb y hy) hf) hw'

theorem integrable_variance (hN : 1 ≤ N) (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) {f : Vec h → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => weight D s N y * variance (D y) f) I := by
  simp only [variance, mul_sub]
  exact (integrable_avg hN hI hg hb s (hf.pow 2)).sub (integrable_mean_sq hN hI hg hb s hf)

/-- Normalized Fubini for a conditional statistic. -/
theorem conditional_expect (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (N : ℕ) (f : Vec (N*h) → ℝ) (hf : Continuous f)
    (g : ℝ → ℝ) (he : ∀ y ∈ I, (∫ x in repeatSet (D y) N, f x) = volume.real (D y)^N * g y) :
    (∫ x, f x * marginal D I s N x) / (∫ x, marginal D I s N x) = expect D I s N g := by
  rw [(integrate_conditionally hI hg s N f hf g he).2, (marginal_mass hI hg hb s N).2]
  rfl

theorem marginal_cov (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (N : ℕ) (u v : Fin (N*h)) :
    (∫ x, x u * x v * marginal D I s N x) / (∫ x, marginal D I s N x) =
      diag N (A D I s N) u v := by
  rw [conditional_expect hI hg hb s N (fun x => x u * x v) (by fun_prop)
    (fun y => diag N (cov (D y)) u v) (fun y hy => conditional_cov (hb y hy) u v)]
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
  by_cases hij : i = j <;> simp [diag_apply, hij, A, expect]

theorem expect_const_mul (D : ℝ → Set (Vec h)) (I : Set ℝ) (s : ℝ) (N : ℕ)
    (c : ℝ) (f : ℝ → ℝ) : expect D I s N (fun y => c * f y) = c * expect D I s N f := by
  unfold expect
  simp_rw [mul_left_comm (weight D s N _) c, integral_const_mul, mul_div_assoc]

theorem expect_add {s : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun y => weight D s N y * f y) I)
    (hg : IntegrableOn (fun y => weight D s N y * g y) I) :
    expect D I s N (fun y => f y + g y) = expect D I s N f + expect D I s N g := by
  unfold expect
  simp_rw [mul_add, integral_add hf hg, add_div]

theorem marginal_quad (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (N : ℕ) (M : Mat h) :
    (∫ x, quad (diag N M) x * marginal D I s N x) / (∫ x, marginal D I s N x) =
      (N : ℝ) * expect D I s N (fun y => avg (D y) (quad M)) := by
  rw [conditional_expect hI hg hb s N _ (quad_cont (diag N M))
    (fun y => (N : ℝ) * avg (D y) (quad M)) (fun y hy => conditional_quad (hb y hy) N M),
    expect_const_mul]

theorem marginal_quad_sq (hN : 1 ≤ N) (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (M : Mat h) :
    (∫ x, (quad (diag N M) x)^2 * marginal D I s N x) / (∫ x, marginal D I s N x) =
      (N : ℝ) * expect D I s N (fun y => variance (D y) (quad M)) +
        (N : ℝ)^2 * expect D I s N (fun y => (avg (D y) (quad M))^2) := by
  rw [conditional_expect hI hg hb s N (fun x => (quad (diag N M) x)^2)
    ((quad_cont _).pow 2) (fun y => (N : ℝ) * variance (D y) (quad M) +
      (N : ℝ)^2 * (avg (D y) (quad M))^2) (fun y hy => conditional_quad_sq (hb y hy) N M)]
  rw [expect_add, expect_const_mul, expect_const_mul]
  · simp_rw [mul_left_comm (weight D s N _) (N : ℝ)]
    exact (integrable_variance hN hI hg hb s (quad_cont M)).const_mul _
  · simp_rw [mul_left_comm (weight D s N _) ((N : ℝ)^2)]
    exact (integrable_mean_sq hN hI hg hb s (quad_cont M)).const_mul _

end Stationary.Amplify
