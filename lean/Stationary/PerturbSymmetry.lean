-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.PerturbGeometry

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Perturb
open Facet Chord.Geometry
variable {h : ℕ} {R : Rows h}

/-- Permuting the lifted coordinates stays on the diagonal complement. -/
theorem lift_permuted (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h) :
    lift R (R.mulVec (lift R x ∘ σ)) = lift R x ∘ σ := by
  ext i
  rw [lift_project hR]
  have hs : ∑ j, (lift R x ∘ σ) j = 0 :=
    (Equiv.sum_comp σ (lift R x)).trans (sum_lift hR x)
  rw [hs, zero_div, sub_zero]

def perm (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) : Vec h ≃ₗ[ℝ] Vec h where
  toFun x := R.mulVec (lift R x ∘ σ)
  invFun x := R.mulVec (lift R x ∘ σ.symm)
  left_inv x := by
    dsimp only
    rw [lift_permuted hR, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      project_lift hR]
  right_inv x := by
    dsimp only
    rw [lift_permuted hR, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
      project_lift hR]
  map_add' x y := by
    simp only [lift, Matrix.mulVec_add]
    exact Matrix.mulVec_add _ (R.transpose.mulVec x ∘ σ) (R.transpose.mulVec y ∘ σ)
  map_smul' a x := by
    simp only [lift, Matrix.mulVec_smul, RingHom.id_apply]
    exact Matrix.mulVec_smul _ a (R.transpose.mulVec x ∘ σ)

theorem lift_perm (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h)
    (i : Fin (h+1)) : lift R (perm hR σ x) i = lift R x (σ i) :=
  congrFun (lift_permuted hR σ x) i

theorem perm_extrema (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h) :
    hi R (perm hR σ x) = hi R x ∧ lo R (perm hR σ x) = lo R x := by
  obtain ⟨i, hi'⟩ := hi_attained R x
  obtain ⟨j, hj⟩ := lo_attained R x
  obtain ⟨k, hk⟩ := hi_attained R (perm hR σ x)
  obtain ⟨l, hl⟩ := lo_attained R (perm hR σ x)
  constructor
  · apply le_antisymm
    · rw [hk, lift_perm]
      exact lift_le_hi _ _ _
    · rw [hi', ← σ.apply_symm_apply i, ← lift_perm]
      exact lift_le_hi _ _ _
  · apply le_antisymm
    · rw [hj, ← σ.apply_symm_apply j, ← lift_perm]
      exact lo_le_lift _ _ _
    · rw [hl, lift_perm]
      exact lo_le_lift _ _ _

theorem perm_normSq (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h) :
    normSq (perm hR σ x) = normSq x := by
  rw [← sq_lift hR, ← sq_lift hR x]
  simp only [normSq, dotProduct, lift_perm]
  exact Equiv.sum_comp σ (fun i => lift R x i * lift R x i)

theorem perm_m (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h) :
    m R (perm hR σ x) = m R x := by
  rw [m, (perm_extrema hR σ x).1, (perm_extrema hR σ x).2]
  rfl

theorem perm_W (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (x : Vec h) :
    W R (perm hR σ x) = W R x := by
  simp only [W, C, Z, p, (perm_extrema hR σ x).1, (perm_extrema hR σ x).2, perm_normSq]

theorem perm_B (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) :
    perm hR σ '' B R = B R := by
  have he (x : Vec h) : perm hR σ x ∈ B R ↔ x ∈ B R := by
    simp only [B, B0, mem_ofPred_eq, p, (perm_extrema hR σ x).1, (perm_extrema hR σ x).2,
      perm_W]
  ext y
  obtain ⟨x, rfl⟩ := (perm hR σ).surjective y
  rw [(perm hR σ).injective.mem_set_image, he]

theorem avg_perm (hR : Facet.Frame R) (σ : Equiv.Perm (Fin (h+1))) (f : Vec h → ℝ) :
    avg (B R) f = avg (B R) (fun x => f (perm hR σ x)) := by
  have he := Zono.avg_linear (perm hR σ) (body_B hR).compact f
  rw [perm_B] at he
  exact he

/-- The lift of a weighted first moment is fixed, hence constant in the ambient coordinates. -/
theorem invariant_first (hR : Facet.Frame R) (g : Vec h → ℝ)
    (hg : ∀ σ x, g (perm hR σ x) = g x) (i j : Fin (h+1)) :
    avg (B R) (fun x => g x * lift R x i) = avg (B R) (fun x => g x * lift R x j) := by
  rw [avg_perm hR (Equiv.swap i j)]
  simp only [hg, lift_perm, Equiv.swap_apply_left]

theorem row_sum (hR : Facet.Frame R) (i : Fin h) : ∑ k, R i k = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hR.1 i

theorem row_dot (hR : Facet.Frame R) (i j : Fin h) :
    ∑ k, R i k * R j k = (1 : Mat h) i j := by
  simpa [Matrix.mul_apply] using congrArg (fun A => A i j) hR.2

/-- Pull a coordinate back from the diagonal complement under the weighted integral. -/
theorem avg_row (hR : Facet.Frame R) (i : Fin h) {g : Vec h → ℝ} (hg : Continuous g) :
    avg (B R) (fun x => g x * x i) =
      ∑ k, R i k * avg (B R) (fun x => g x * lift R x k) := by
  have he (x : Vec h) : g x * x i = ∑ k, R i k * (g x * lift R x k) := by
    conv_lhs => rhs; rw [← project_lift hR x]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (g x)]
  simp_rw [he]
  simp only [avg]
  rw [integral_finsetSum, Finset.sum_div]
  · simp_rw [integral_const_mul, mul_div_assoc]
  · intro k _
    exact (continuous_const.mul (hg.mul ((continuous_apply k).comp (cont_lift R)))).continuousOn.integrableOn_compact
      (body_B hR).compact

theorem avg_first_zero (hR : Facet.Frame R) {g : Vec h → ℝ} (hc : Continuous g)
    (hg : ∀ σ x, g (perm hR σ x) = g x) (i : Fin h) :
    avg (B R) (fun x => g x * x i) = 0 := by
  rw [avg_row hR i hc]
  calc
    _ = ∑ k, R i k * avg (B R) (fun x => g x * lift R x 0) :=
      Finset.sum_congr rfl fun k _ => congrArg _ (invariant_first hR g hg k 0)
    _ = 0 := by rw [← Finset.sum_mul, row_sum hR, zero_mul]


theorem perm_pair {i j k l : Fin (h+1)} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin (h+1)), σ i = k ∧ σ j = l := by
  let e := Equiv.swap i k
  have he : e i = k := Equiv.swap_apply_left _ _
  have hne : k ≠ e j := he ▸ e.injective.ne hij
  exact ⟨e.trans (Equiv.swap (e j) l), by
    rw [Equiv.trans_apply, he, Equiv.swap_apply_of_ne_of_ne hne hkl],
    by simp⟩

/-- A permutation-invariant ambient matrix is scalar plus a constant matrix. -/
theorem perm_matrix (A : Mat (h+1))
    (ha : ∀ (σ : Equiv.Perm (Fin (h+1))) i j, A i j = A (σ i) (σ j)) :
    ∃ c d : ℝ, ∀ i j, A i j = (if i = j then c else 0) + d := by
  have hd : ∃ d : ℝ, ∀ i j, i ≠ j → A i j = d := by
    by_cases he : ∃ i j : Fin (h+1), i ≠ j
    · obtain ⟨k,l,hkl⟩ := he
      refine ⟨A k l, fun i j hij => ?_⟩
      obtain ⟨σ, hσ, hσ'⟩ := perm_pair hij hkl
      rw [ha σ i j, hσ, hσ']
    · exact ⟨0, fun i j hij => (he ⟨i,j,hij⟩).elim⟩
  obtain ⟨d, hd⟩ := hd
  refine ⟨A 0 0 - d, d, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    simp [ha (Equiv.swap i 0) i i]
  · simp [hij, hd i j hij]

theorem invariant_second (hR : Facet.Frame R) (g : Vec h → ℝ)
    (hg : ∀ σ x, g (perm hR σ x) = g x) :
    ∃ c d : ℝ, ∀ i j, avg (B R) (fun x => g x * lift R x i * lift R x j) =
      (if i = j then c else 0) + d := by
  apply perm_matrix (Matrix.of fun i j => avg (B R) (fun x => g x * lift R x i * lift R x j))
  intro σ i j
  simp only [Matrix.of_apply]
  rw [avg_perm hR σ]
  simp only [hg, lift_perm]

theorem avg_second_scalar (hR : Facet.Frame R) {g : Vec h → ℝ} (hc : Continuous g)
    (hg : ∀ σ x, g (perm hR σ x) = g x) :
    ∃ c : ℝ, ∀ i j, avg (B R) (fun x => g x * x i * x j) = c * (1 : Mat h) i j := by
  obtain ⟨c,d,hcd⟩ := invariant_second hR g hg
  have he (i : Fin h) (k : Fin (h+1)) :
      avg (B R) (fun x => g x * x i * lift R x k) = R i k * c := by
    simp_rw [mul_right_comm (g _) (_ : ℝ) (lift R _ k)]
    rw [avg_row hR i (g := fun x => g x * lift R x k) (hc.mul ((continuous_apply k).comp (cont_lift R)))]
    simp_rw [hcd, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, row_sum hR]
    simp [mul_ite]
  refine ⟨c, fun i j => ?_⟩
  rw [avg_row hR j (g := fun x => g x * x i) (hc.mul (continuous_apply i))]
  simp_rw [he, ← mul_assoc]
  rw [← Finset.sum_mul, row_dot hR]
  simp [Matrix.one_apply, eq_comm (a := j), mul_comm]

/-- Trace fixes the scalar even for a signed weight. -/
theorem avg_second (hR : Facet.Frame R) {g : Vec h → ℝ} (hc : Continuous g)
    (hg : ∀ σ x, g (perm hR σ x) = g x) (i j : Fin h) :
    avg (B R) (fun x => g x * x i * x j) =
      avg (B R) (fun x => g x * normSq x) / (h : ℝ) * (1 : Mat h) i j := by
  obtain ⟨c, he⟩ := avg_second_scalar hR hc hg
  have ht : avg (B R) (fun x => g x * normSq x) = (h : ℝ) * c := by
    calc
      _ = ∑ i : Fin h, avg (B R) (fun x => g x * x i * x i) := by
        simp only [avg, normSq, dotProduct, Finset.mul_sum, ← mul_assoc]
        rw [integral_finsetSum, Finset.sum_div]
        exact fun i _ => ((hc.mul (continuous_apply i)).mul (continuous_apply i)).continuousOn.integrableOn_compact
          (body_B hR).compact
      _ = _ := by simp [he]
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  rw [he, ht, mul_div_cancel_left₀ _ hh]

theorem cov_B (hR : Facet.Frame R) :
    cov (B R) = (avg (B R) normSq / h) • (1 : Mat h) := by
  ext i j
  simpa [cov, Matrix.smul_apply] using
    avg_second hR (g := fun _ => 1) continuous_const (fun _ _ => rfl) i j

theorem avg_normSq_pos (hR : Facet.Frame R) (hh : 0 < h) : 0 < avg (B R) normSq := by
  have hi : 0 < cov (B R) ⟨0, hh⟩ ⟨0, hh⟩ := (body_B hR).cov_posDef.diag_pos
  rw [cov_B hR, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
  exact (zero_mul (h : ℝ)) ▸ (lt_div_iff₀ (show 0 < (h : ℝ) by positivity)).mp hi

end Stationary.Perturb
