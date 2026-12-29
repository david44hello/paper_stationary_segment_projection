-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Stationary.OneCubeMoments

@[expose] public section

/-!
# Equation (6.2) for an actual cube plus a segment

Use the diagonal plus rank-one covariance to evaluate the determinant,
then identify the normalized minors with the parameterization in `Stationary.One`.
-/

noncomputable section
open Set MeasureTheory Segments

namespace Stationary.One

variable {n : ℕ}

namespace Cube

/-- The diagonal plus rank-one determinant, expanded by the omitted coordinate. -/
theorem det_rank_one {d : Vec n} (hd : ∀ i, d i ≠ 0) (u v : Vec n) :
    (Matrix.diagonal d + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v).det =
      (∏ i, d i) + ∑ i, u i * v i * ∏ j ∈ Finset.univ.erase i, d j := by
  let z : Vec n := fun i => u i / d i
  have h : Matrix.diagonal d * Matrix.replicateCol Unit z = Matrix.replicateCol Unit u := by
    ext i
    simp [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, z, mul_div_cancel₀ _ (hd i)]
  have he : Matrix.diagonal d + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v =
      Matrix.diagonal d * (1 + Matrix.replicateCol Unit z * Matrix.replicateRow Unit v) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h]
  rw [he, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_diagonal, dotProduct, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ d (Finset.mem_univ i)]
  dsimp [z]
  field_simp [hd i]

theorem iso_eq_det (v : Vec n) :
    iso (body v) = baseWeight v ^ 2 * ((3 : ℝ) • cov (body v)).det := by
  rw [iso, volume_body, Matrix.det_smul, Fintype.card_fin, baseWeight,
    show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
  have hd := denom_pos v
  field_simp

/-- First equality of (6.2), with the added vector itself as input. -/
theorem iso_body (v : Vec n) :
    iso (body v) = minorSum (Fin.cons (baseWeight v) (weights v)) := by
  have hd (i : Fin n) : 1 + 2 * weights v i ≠ 0 := by
    have h := weights_nonneg v i
    positivity
  rw [iso_eq_det, three_cov, det_rank_one hd, minorSum_cons, mul_add]
  congr 1
  rw [minorSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : weights v i ^ 2 = baseWeight v ^ 2 * v i ^ 2 := by
    rw [weights, baseWeight, div_pow, div_pow, sq_abs, one_pow]
    ring
  rw [h]
  ring

end Cube

theorem dirMass_smul (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    dirMass (t • w) = t * dirMass w := by
  simp [dirMass, abs_mul, abs_of_nonneg ht, Finset.mul_sum]

theorem cube_addSegment_eq (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    addSegment (cube n) w t = Cube.body (t • w) := by
  ext x
  constructor
  · rintro ⟨y, hy, r, ⟨hr, hr'⟩, rfl⟩
    rcases ht.eq_or_lt with h | h
    · have h0 : r = 0 := by linarith
      exact ⟨y, hy, 0, ⟨by norm_num, by norm_num⟩, by simp [h0]⟩
    · refine ⟨y, hy, r / t, ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩, ?_⟩
      · simpa using hr
      · simpa using hr'
      · rw [smul_smul, div_mul_cancel₀ _ h.ne']
  · rintro ⟨y, hy, r, ⟨hr, hr'⟩, rfl⟩
    refine ⟨y, hy, r * t, ⟨?_, ?_⟩, by rw [smul_smul]⟩
    · simpa using mul_le_mul_of_nonneg_right hr ht
    · simpa using mul_le_mul_of_nonneg_right hr' ht

theorem cube_normalized_minors (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    Fin.cons (Cube.baseWeight (t • w)) (Cube.weights (t • w)) =
      p (dirWeights w) (parameter (dirMass w) t) := by
  have hd : 0 < 1 + t * dirMass w :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (dirMass_nonneg w))
  unfold p parameter Cube.baseWeight Cube.weights
  rw [dirMass_smul w ht]
  have h0 : 1 / (1 + t * dirMass w) = 1 - t * dirMass w / (1 + t * dirMass w) := by
    field_simp
    ring
  rw [h0]
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, dirWeights]
  by_cases hw : w = 0
  · simp [hw]
  · have hm := dirMass_pos hw
    field_simp

theorem volume_addSegment_cube (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (addSegment (cube n) w t) = 2 ^ n * (1 + t * dirMass w) := by
  rw [cube_addSegment_eq w ht, Cube.volume_body, dirMass_smul w ht]

/-- The first equality in (6.2). This includes dimension zero, zero length,
the zero vector, and any pattern of vanishing coordinates. -/
theorem iso_addSegment_cube (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    iso (addSegment (cube n) w t) = lengthValue (dirWeights w) (dirMass w) t := by
  rw [cube_addSegment_eq w ht, Cube.iso_body, cube_normalized_minors w ht]
  rfl

end Stationary.One
