-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.ProductsBodyPlane

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {n : ℕ} {V : Set (Vec n)} {w : Vec n} {b : ℝ}

open Matrix

def splitIndex (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (.inr ()) Sum.inl
  left_inv x := by cases x <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

theorem split_enlarge (l : ℝ) (A : Mat n) :
    (enlarge l A).submatrix (splitIndex n) (splitIndex n) =
      fromBlocks A 0 0 (Matrix.of (fun _ _ : Unit => l)) := by
  ext (i|i) (j|j) <;> simp [splitIndex]

theorem det_enlarge (l : ℝ) (A : Mat n) :
    (enlarge l A).det = l * A.det := by
  rw [← det_submatrix_equiv_self (splitIndex n), split_enlarge, det_fromBlocks_zero₂₁,
    det_eq_elem_of_subsingleton _ (), Matrix.of_apply, mul_comm]

theorem adj_enlarge (l : ℝ) (A : Mat n) (w : Vec n) :
    up w ⬝ᵥ (enlarge l A).adjugate *ᵥ up w = A.det + l * (w ⬝ᵥ A.adjugate *ᵥ w) := by
  let e := splitIndex n
  have he : up w ∘ e = Sum.elim w (fun _ : Unit => (1 : ℝ)) := by
    funext i
    cases i <;> simp [e,splitIndex,up,pt]
  have heq : up w ⬝ᵥ (enlarge l A).adjugate *ᵥ up w =
      (up w ∘ e) ⬝ᵥ ((enlarge l A).submatrix e e).adjugate *ᵥ (up w ∘ e) := by
    rw [adjugate_submatrix_equiv_self, submatrix_mulVec_equiv]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      comp_equiv_dotProduct_comp_equiv]
  rw [heq, he, split_enlarge, adjugate_blocks, quadratic_blocks,
    det_eq_elem_of_subsingleton _ (), Matrix.of_apply,
    adjugate_eq_one_of_card_eq_one (by simp : Fintype.card Unit = 1),
    smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, one_mulVec]
  have h1 : (fun _ : Unit => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = 1 := by simp [dotProduct]
  rw [h1, smul_eq_mul, smul_eq_mul, mul_one, add_comm]

/-- Unwhitened linear part, after dividing raw moments by the changing volume. -/
def core (a : ℝ) (H T : Mat n) (u : ℝ) := H + u • (T - a • H)

def mainDet (v a : ℝ) (H T : Mat n) (u : ℝ) := 4^n * (core a H T u).det / v^2

def mainAdj (v a : ℝ) (H T : Mat n) (w : Vec n) (u : ℝ) :=
  4^n * (w ⬝ᵥ (core a H T u).adjugate *ᵥ w) / v^2

theorem core_enlarge (a : ℝ) (H T : Mat n) (u : ℝ) :
    core (a+1) (enlarge 1 H) (enlarge (a+3) (H+T)) u =
      enlarge (1+2*u) (core a H T u) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [core, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, enlarge_ss, enlarge_00, enlarge_0s,
    enlarge_s0] <;> ring

theorem mainDet_enlarge (v a : ℝ) (H T : Mat n) (u : ℝ) :
    mainDet (2*v) (a+1) (enlarge 1 H) (enlarge (a+3) (H+T)) u =
      (1+2*u) * mainDet v a H T u := by
  rw [mainDet, core_enlarge, det_enlarge, mainDet, pow_succ]
  ring

theorem mainAdj_enlarge (v a : ℝ) (H T : Mat n) (w : Vec n) (u : ℝ) :
    mainAdj (2*v) (a+1) (enlarge 1 H) (enlarge (a+3) (H+T)) (up w) u =
      mainDet v a H T u + (1+2*u) * mainAdj v a H T w u := by
  rw [mainAdj, core_enlarge, adj_enlarge, mainDet, mainAdj, pow_succ]
  ring

/-- For any two-dimensional pencil, its determinant has degree at most two,
and the adjugate quadratic form has degree at most one. -/
theorem plane_coeff_exists (v a : ℝ) (H T : Mat 2) (w : Vec 2)
    {I : ℝ} (hi : I ≠ 0) (h0 : mainDet v a H T 0 = I) :
    ∃ c : Coeff, (∀ u, mainDet v a H T u = I * detPoly c u) ∧
      ∀ u, mainAdj v a H T w u = I * adjPoly c u := by
  let B := T - a • H
  let d := H 0 0 * B 1 1 + B 0 0 * H 1 1 - H 0 1 * B 1 0 - B 0 1 * H 1 0
  let l := fun x : ℝ => (4^2 * x / v^2) / I
  refine ⟨(l d, l B.det, l (w ⬝ᵥ H.adjugate *ᵥ w), l (w ⬝ᵥ B.adjugate *ᵥ w)), ?_, ?_⟩
  · intro u
    have he : (core a H T u).det = H.det + d * u + B.det * u^2 := by
      change (H + u • B).det = _
      simp [det_fin_two, d]
      ring
    simp [mainDet,core] at h0
    rw [mainDet,he,detPoly]
    dsimp only [l]
    field_simp
    linear_combination h0
  · intro u
    have he : (core a H T u).adjugate = H.adjugate + u • B.adjugate := by
      change (H + u • B).adjugate = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]
    rw [mainAdj, he, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      adjPoly]
    dsimp only [l]
    field_simp

/-- The symmetric update needed for the interval products. Expand by rows in
the transpose. With one row replaced by w, the earlier additions are multiples
of this row and drop out. -/
theorem symmetric_update (M : Mat n) (w : Vec n) (r : ℝ) :
    (M + r • vecMulVec w w).det = M.det + r * (w ⬝ᵥ M.adjugate *ᵥ w) := by
  let N (s : Finset (Fin n)) : Mat n := Matrix.of (fun i j =>
    M j i + (if i ∈ s then r*w i else 0) * w j)
  have ht (s : Finset (Fin n)) :
      (N s).det = M.det + ∑ i ∈ s, r*w i * (M.adjugate *ᵥ w) i := by
    induction s using Finset.induction_on with
    | empty =>
      have he : N ∅ = Mᵀ := by ext i j; simp [N]
      simp [he]
    | @insert k s hk ih =>
      have hrow : N (insert k s) = (N s).updateRow k ((N s) k + (r*w k) • w) := by
        ext i j
        by_cases hi : i = k
        · simp [hi,N,hk]
        · simp [N,hi]
      have hdet : ((N s).updateRow k w).det = (M.adjugate *ᵥ w) k := by
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply,
          ← Matrix.det_transpose (M.updateCol k w), ← Matrix.updateRow_transpose]
        apply Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun i => if i ∈ s then r*w i else 0) k (by simp [hk])
        intro i j
        by_cases hi : i = k
        · simp [hi,hk]
        · simp [N,hi]
      rw [hrow, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hdet,
        ih, Finset.sum_insert hk]
      ring
  have hN : N Finset.univ = (M + r • vecMulVec w w)ᵀ := by
    ext i j
    simp [N,vecMulVec]
    ring
  have hu := ht Finset.univ
  rw [hN,det_transpose] at hu
  rw [hu, dotProduct, Finset.mul_sum]
  simp only [mul_assoc]

variable {v a : ℝ} {H T : Mat n}

theorem Pencil.value (h : Pencil V w v a H T) (ha : 0 < a)
    (hb : 0 ≤ b) :
    iso (addSegment V w b) =
      (1 - fraction a b)^2 * mainDet v a H T (b / (1+a*b)) +
      (b / (1+a*b))^2 * (3 - 2*fraction a b) * mainAdj v a H T w (b / (1+a*b)) := by
  let d := 1+a*b
  let u := b/d
  let r := b^2 * (3+a*b)/d
  have hd : 0 < d := by unfold d; positivity
  have hv := h.pos
  let M := core a H T u + r • vecMulVec w w
  have hm : ∀ i j : Fin n, (∫ x in addSegment V w b, 3 * x i * x j) =
      ((v*d) • M) i j := by
    intro i j
    rw [h.mom b hb]
    simp only [M,core,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply,
      smul_eq_mul,momentTerm,u,r]
    field_simp
    unfold d
    ring
  rw [iso_of_moment (h.vol b hb) _ hm, det_smul, Fintype.card_fin, pow_add]
  have hcancel : 4 ^ n * ((v*d)^n * M.det) / ((v*d)^n * (v*d)^2) =
      4 ^ n * M.det / (v*d)^2 := by
    rw [mul_left_comm, mul_div_mul_left _ _ (by positivity : (v*d)^n ≠ 0)]
  rw [hcancel]
  unfold M
  rw [symmetric_update]
  unfold mainDet mainAdj fraction r u d
  field_simp
  ring

theorem plane_coeff {ε : ℝ} (he : 0 ≤ ε) :
    (∀ u, mainDet (4*(1+2*ε)) 1 (planeH ε) (planeT ε) u =
          baseValue ε * detPoly (epsilonCoeff ε) u) ∧
    (∀ u, mainAdj (4*(1+2*ε)) 1 (planeH ε) (planeT ε) (planeDir ε) u =
          baseValue ε * adjPoly (epsilonCoeff ε) u) := by
  have h := plane_pencil he
  have h0 := (h.value zero_lt_one (le_refl 0)).symm.trans (plane_value he (le_refl 0))
  simp [fraction, planarValue_zero] at h0
  obtain ⟨c,hD,hA⟩ := plane_coeff_exists _ _ _ _ (planeDir ε) (baseValue_pos he).ne' h0
  suffices hc : c = epsilonCoeff ε by rw [← hc]; exact ⟨hD,hA⟩
  apply coeff_of_planarValue he
  intro b hb
  have hp := speed_pos he
  have ht : 0 ≤ b / speed ε := by positivity
  have hv := (h.value zero_lt_one ht).symm.trans (plane_value he ht)
  rw [hD, hA, div_mul_cancel₀ _ hp.ne'] at hv
  have hf : b / speed ε = areaRate ε * b := by
    unfold speed areaRate
    field_simp
  rw [hf] at hv
  unfold planar lengthFraction
  simp only [fraction, one_mul] at hv
  rw [← hv]
  ring

end Stationary.Products
