-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

/-- N identical diagonal blocks. -/
def diag (N : ℕ) (M : Mat h) : Mat (N*h) := Matrix.of fun u v =>
  let a : Fin N × Fin h := finProdFinEquiv.symm u
  let b : Fin N × Fin h := finProdFinEquiv.symm v
  if a.1 = b.1 then M a.2 b.2 else 0

theorem diag_apply (M : Mat h) (i j : Fin N) (a b : Fin h) :
    diag N M (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) =
      if i = j then M a b else 0 := by
  simp only [diag, Matrix.of_apply, Equiv.symm_apply_apply]

theorem diag_symm {M : Mat h} (hM : M.IsSymm) (N : ℕ) : (diag N M).IsSymm := by
  ext u v
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
  simp only [Matrix.transpose_apply, diag_apply, diag_apply, eq_comm (a := j), hM.apply a b]

theorem sum_blocks (f : Fin (N*h) → ℝ) :
    ∑ k, f k = ∑ i : Fin N, ∑ j : Fin h, f (finProdFinEquiv (i,j)) := by
  rw [← (finProdFinEquiv (m := N) (n := h)).sum_comp f, Fintype.sum_prod_type]

theorem diag_mul (M C : Mat h) (N : ℕ) :
    diag N M * diag N C = diag N (M*C) := by
  ext u v
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
  rw [Matrix.mul_apply, sum_blocks, diag_apply]
  simp only [diag_apply, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases hij : i = j <;> simp [hij, Matrix.mul_apply]

theorem diag_trace (M : Mat h) (N : ℕ) : (diag N M).trace = (N : ℝ) * M.trace := by
  rw [Matrix.trace, sum_blocks]
  simp [diag_apply, Matrix.trace]

theorem diag_quad (M : Mat h) (x : Vec (N*h)) :
    quad (diag N M) x = ∑ i, quad M (blocks x i) := by
  unfold quad dotProduct
  rw [sum_blocks]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  change _ * (∑ k, diag N M (finProdFinEquiv (i,a)) k * x k) = _
  rw [sum_blocks]
  simp only [diag_apply, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

theorem quad_cont (M : Mat h) : Continuous (quad M) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop

end Stationary.Amplify
