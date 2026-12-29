-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.EndpointCurve
public import Stationary.EndpointReverse

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
namespace Stationary.Endpoint

variable {h : ℕ}

/-- Splitting off the first coordinate. The off-diagonal block contributes
twice the squared length of its column. -/
theorem split_trace {X : Mat (h+1)} {Y : Mat h} (hx : X.IsSymm)
    (ht : ∀ i j : Fin h, X i.succ j.succ = Y i j) :
    X.trace = X 0 0 + Y.trace ∧ X 0 0 ^ 2 + (Y*Y).trace ≤ (X*X).trace := by
  have he (i : Fin h) : X i.succ 0 = X 0 i.succ :=
    congrArg (fun M : Mat (h+1) => M 0 i.succ) hx.eq
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, ht]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ, ht, he,
      Finset.sum_add_distrib]
    have hn : 0 ≤ ∑ i : Fin h, X 0 i.succ * X 0 i.succ :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith only [hn]

variable {K : Set (Vec (h+1))} {B : Set (Vec h)}

theorem ratio_eq (hK : Body K) (hB : Body B) (hi : cov K = 1) :
    iso K / iso B = 3 / ((volume.real K / (2 * volume.real B))^2 * (cov B).det) := by
  rw [iso, iso, hi, Matrix.det_one, pow_succ]
  field_simp [hK.vol_pos.ne', hB.vol_pos.ne', hB.cov_posDef.det_pos.ne']
  ring

/-- Proposition 5.1 for a vertical segment. -/
theorem vertical_bounds (drift : Drift) (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (hK : Body K) (hi : cov K = 1) :
    let B := base K
    let p := volume.real K / (2 * volume.real B)
    ∃ D : ℝ, HasDerivWithinAt (fun t => Real.log (iso (addSegment K (vertical h) t)))
      (D/p) (Ici 0) 0 ∧
      3/p^2 * Real.exp (-D-3) ≤ iso K / iso B ∧ iso K / iso B ≤ 3/p^2 * Real.exp (1.46-D) := by
  obtain ⟨m,r,H⟩ := profile hK
  let X := ends (base K) m r - 1
  have hx : X.IsSymm := (ends_symm _ _ _).sub Matrix.isSymm_one
  have ht (i j : Fin h) : X i.succ j.succ = (cov (base K) - 1) i j := by
    simp [X, ends_tail, Matrix.one_apply]
  obtain ⟨htr, hsq⟩ := split_trace hx ht
  have ha : -1 ≤ X 0 0 := by
    simp only [X, Matrix.sub_apply, Matrix.one_apply_eq]
    linarith only [ends_nonneg H.data.body m r]
  have hH : ((cov (base K)-1)*(cov (base K)-1)).trace ≤ 5.49 - X 0 0 ^ 2 := by
    have he : (X*X).trace ≤ 5.49 := H.endpoint_trace drift hh hi
    linarith only [he, hsq]
  refine ⟨X.trace - 2, ?_, ?_⟩
  · rw [H.width_eq]
    exact H.log_deriv hi
  · rw [ratio_eq hK H.data.body hi]
    exact Loss.loss_bounds H.data.body.cov_posDef ha (by linarith only [htr]) hH
      (reverse_trace var hh H hi)

/-- Use the prescribed projection as the last h rows of the orthogonal map.
This also identifies the quotient as a set, including its volume. -/
theorem rotate {e : Vec (h+1)} {P : Matrix (Fin h) (Fin (h+1)) ℝ}
    (he : normSq e = 1) (hp : Projection e P) (hK : Body K) (hi : cov K = 1) :
    ∃ A : Vec (h+1) ≃ₗ[ℝ] Vec (h+1),
      A e = vertical h ∧ base (A '' K) = P.mulVec '' K ∧
      cov (A '' K) = 1 ∧ volume.real (A '' K) = volume.real K := by
  let R : Mat (h+1) := Matrix.of (Fin.cons (α := fun _ => Vec (h+1)) e (fun i => P i))
  have hz : R 0 = e := rfl
  have hs (i : Fin h) : R i.succ = P i := by
    funext j
    simp [R]
  have hperp (i : Fin h) : dotProduct (P i) e = 0 := congrFun hp.1 i
  have hrows (i j : Fin h) : dotProduct (P i) (P j) = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply]
    exact congrArg (fun M : Mat h => M i j) hp.2
  have hR : R * R.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change dotProduct (R i) (R j) = _
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact he
    · rename_i i
      rw [dotProduct_comm]
      simp [hz, hs, hperp, (Fin.succ_ne_zero i).symm]
    · simp [hz, hs, hperp]
    · simp [hs, hrows]
  have hr := (Matrix.isUnit_iff_isUnit_det R).mpr (Matrix.isUnit_det_of_right_inverse hR)
  let A := R.toLinearEquiv' hr.invertible
  have hA : LinearMap.toMatrix' A.toLinearMap = R := Matrix.toMatrix'_mulVecLin _
  have hcol : R.transpose.mulVec (vertical h) = e := by
    rw [vertical, Matrix.mulVec_single_one]
    exact hz
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · change R.mulVec e = _
    rw [← hcol, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  · rw [base, image_image]
    congr 1
  · rw [Zono.cov_linear A hK.compact, hA, hi, Matrix.mul_one, hR]
  · have hd := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    have habs : |R.det| = 1 := by nlinarith [sq_abs R.det, abs_nonneg R.det]
    rw [Zono.volume_linear A hK.compact, ← LinearMap.det_toMatrix', hA, habs, one_mul]

/-- Proposition 5.1, for every normalized body and orthogonal projection. -/
theorem endpointBounds (drift : Drift) (var : Inputs.QuadraticVariance) : EndpointBounds := by
  intro h hh K hK hi e P he hp
  obtain ⟨A,ha,hB,hcov,hvol⟩ := rotate he hp hK hi
  have hseg (t : ℝ) : iso (addSegment (A '' K) (vertical h) t) = iso (addSegment K e t) := by
    have heq := segmentImage one_pos (show A e = (1 : ℝ) • vertical h by rw [one_smul, ha]) K t
    rw [mul_one] at heq
    rw [← heq, Zono.iso_linear A (Zono.compact_segment hK.compact e t)]
  have hb := vertical_bounds drift var hh (hK.linear_image A) hcov
  simpa only [hB, hvol, hseg, Zono.iso_linear A hK.compact] using hb

end Stationary.Endpoint
