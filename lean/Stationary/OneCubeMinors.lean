-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Stationary.OneCube

@[expose] public section

/-!
# The actual column-deletion minors in equation (6.2)

Deleting an identity column from `(v,I)` leaves the segment column first.
A cycle places it into the omitted slot, preserving the absolute determinant.
-/

noncomputable section
open Segments

namespace Stationary.One

variable {n : ℕ}

namespace Cube

def generators (v : Vec n) : Fin (n + 1) → Vec n :=
  Fin.cons v (fun i => Pi.single i 1)

def omitted (v : Vec n) (i : Fin (n + 1)) : ℝ :=
  |((Zono.matrix (generators v)).submatrix id i.succAbove).det|

theorem zonotope_generators (v : Vec n) : zonotope (generators v) = body v := by
  have hsum (c : Vec (n + 1)) :
      (∑ i, c i • generators v i) = Fin.tail c + c 0 • v := by
    rw [Fin.sum_univ_succ, add_comm]
    congr 1
    ext j
    simp [generators, Finset.sum_apply, Pi.single_apply, Fin.tail, mul_ite]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨Fin.tail c, Zono.mem_cube.mpr fun i => Zono.mem_cube.mp hc i.succ,
      c 0, Zono.mem_cube.mp hc 0, hsum c⟩
  · rintro ⟨y, hy, r, hr, rfl⟩
    refine ⟨Fin.cons r y, Zono.mem_cube.mpr ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hr
      | succ i => simpa using Zono.mem_cube.mp hy i
    · dsimp only
      rw [hsum, Fin.tail_cons, Fin.cons_zero]

@[simp] theorem omitted_zero (v : Vec n) : omitted v 0 = 1 := by
  have h : (Zono.matrix (generators v)).submatrix id (0 : Fin (n + 1)).succAbove = 1 := by
    ext j k
    simp [Zono.matrix, generators, Pi.single_apply, Matrix.one_apply]
  rw [omitted, h, Matrix.det_one, abs_one]

@[simp] theorem omitted_succ (v : Vec n) (i : Fin n) : omitted v i.succ = |v i| := by
  let M := (Zono.matrix (generators v)).submatrix id i.succ.succAbove
  have h : M.submatrix (Equiv.refl _) i.cycleRange = linearPart v (some i) := by
    ext j k
    simp only [M, Matrix.submatrix_apply, id_eq, Equiv.refl_apply, Fin.succAbove_cycleRange]
    by_cases hk : k = i
    · subst k
      simp [Zono.matrix, generators, linearPart]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
        (fun h => hk (Fin.succ_injective _ h))]
      simp [Zono.matrix, generators, linearPart, Pi.single_apply, Matrix.one_apply, hk]
  change |M.det| = _
  rw [← Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) i.cycleRange M, h, det_some]

theorem sum_omitted (v : Vec n) : (∑ i, omitted v i) = 1 + dirMass v := by
  rw [Fin.sum_univ_succ]
  simp [dirMass]

/-- Normalize the maximal minors by their total. The denominator is always positive. -/
def normalized (v : Vec n) (i : Fin (n + 1)) : ℝ := omitted v i / ∑ k, omitted v k

theorem sum_normalized (v : Vec n) : ∑ i, normalized v i = 1 := by
  simp only [normalized, ← Finset.sum_div, sum_omitted]
  exact div_self (denom_pos v).ne'

theorem normalized_eq (v : Vec n) :
    normalized v = Fin.cons (baseWeight v) (weights v) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [normalized, sum_omitted, baseWeight]
  | succ i => simp [normalized, sum_omitted, weights]

theorem normalized_smul (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    normalized (t • w) = p (dirWeights w) (parameter (dirMass w) t) :=
  (normalized_eq _).trans (cube_normalized_minors w ht)

end Cube

/-- Both equalities of (6.2) in terms of actual maximal minors, indexed by the
deleted column. All dimensions and zero coordinates are allowed. -/
theorem oneextra (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    let r := Cube.normalized (t • w)
    iso (addSegment (cube n) w t) = (∑ i, r i ^ 2 *
      ∏ j ∈ Finset.univ.erase i, (1 + 2 * r j)) ∧
    iso (addSegment (cube n) w t) = 1 - ∑ k ∈ Finset.Icc 3 (n + 1), c k * elem r k := by
  have h : iso (addSegment (cube n) w t) = minorSum (Cube.normalized (t • w)) := by
    rw [iso_addSegment_cube w ht, Cube.normalized_smul w ht]
    rfl
  exact ⟨h, h.trans (minorSum_eq (Cube.sum_normalized _))⟩

end Stationary.One
