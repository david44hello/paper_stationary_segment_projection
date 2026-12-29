-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyBlock
public import Stationary.AmplifyProduct

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

variable {K : Set (Vec h)}

/-- Second moments, with zero off-diagonal blocks by conditional centering. -/
theorem conditional_cov (hK : Body K) (u v : Fin (N*h)) :
    (∫ x in repeatSet K N, x u * x v) = volume.real K ^ N * diag N (cov K) u v := by
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
  rw [diag_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact one_block hK i (fun z => z a * z b)
  · rw [ite_eq_right hij]
    simpa only [avg_coordinate hK, blocks, mul_zero] using
      two_blocks hK hij (fun z => z a) (fun z => z b)

theorem conditional_quad (hK : Body K) (N : ℕ) (M : Mat h) :
    (∫ x in repeatSet K N, quad (diag N M) x) =
      volume.real K ^ N * ((N : ℝ) * avg K (quad M)) := by
  simp_rw [diag_quad]
  rw [integral_finsetSum]
  · simp_rw [one_block hK]
    simp [mul_left_comm]
  · exact fun i _ => ((quad_cont M).comp (continuous_block i)).continuousOn.integrableOn_compact
      (compact_repeat hK.compact N)

theorem conditional_pair (hK : Body K) (i j : Fin N) (f : Vec h → ℝ) :
    (∫ x in repeatSet K N, f (blocks x i) * f (blocks x j)) =
      volume.real K ^ N * ((if i = j then variance K f else 0) + (avg K f)^2) := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, variance, sub_add_cancel]
    simp_rw [sq]
    exact one_block hK i (fun z => f z * f z)
  · rw [ite_eq_right hij, zero_add, sq, two_blocks hK hij]

/-- The N diagonal pairs contribute the conditional variance. All N² pairs
contribute the square of the conditional mean. -/
theorem conditional_quad_sq (hK : Body K) (N : ℕ) (M : Mat h) :
    (∫ x in repeatSet K N, (quad (diag N M) x)^2) =
      volume.real K ^ N * ((N : ℝ) * variance K (quad M) +
        (N : ℝ)^2 * (avg K (quad M))^2) := by
  let F (i : Fin N) (x : Vec (N*h)) := quad M (blocks x i)
  have hc (i) : Continuous (F i) := (quad_cont M).comp (continuous_block i)
  have hi (i j) : IntegrableOn (fun x => F i x * F j x) (repeatSet K N) :=
    ((hc i).mul (hc j)).continuousOn.integrableOn_compact (compact_repeat hK.compact N)
  have hex (x : Vec (N*h)) : (quad (diag N M) x)^2 =
      ∑ i, ∑ j, F i x * F j x := by
    rw [diag_quad, sq, Finset.sum_mul_sum]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  have row (i : Fin N) :
      (∫ x in repeatSet K N, ∑ j, F i x * F j x) =
        volume.real K ^ N * (variance K (quad M) + (N : ℝ) * (avg K (quad M))^2) := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    unfold F
    simp_rw [conditional_pair hK]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  simp_rw [row]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Jensen's inequality for the square, proved from the centered square. -/
theorem avg_sq_le (hK : Body K) {f : Vec h → ℝ} (hf : Continuous f) :
    (avg K f)^2 ≤ avg K (fun z => (f z)^2) := by
  let m := avg K f
  have h1 : IntegrableOn (fun z => (f z)^2) K :=
    (hf.pow 2).continuousOn.integrableOn_compact hK.compact
  have h2 : IntegrableOn (fun z => 2*m*f z) K :=
    (hf.continuousOn.integrableOn_compact hK.compact).const_mul _
  have h3 : IntegrableOn (fun _ => m^2) K :=
    continuous_const.continuousOn.integrableOn_compact hK.compact
  have hn : 0 ≤ ∫ z in K, (f z)^2 - 2*m*f z + m^2 :=
    integral_nonneg fun z => by
      change 0 ≤ (f z)^2 - 2*m*f z + m^2
      nlinarith [sq_nonneg (f z - m)]
  have h12 : IntegrableOn (fun z => (f z)^2 - 2*m*f z) K := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    setIntegral_const, smul_eq_mul] at hn
  have hmean : (∫ z in K, f z) = m * volume.real K :=
    (div_mul_cancel₀ _ (vol_pos hK).ne').symm
  rw [hmean] at hn
  change m^2 ≤ (∫ z in K, (f z)^2) / volume.real K
  apply (le_div_iff₀ (vol_pos hK)).mpr
  linarith

end Stationary.Amplify
