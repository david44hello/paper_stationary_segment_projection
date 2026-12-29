-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Raw

set_option autoImplicit false

variable {n : ℕ} {f : Vec n → ℝ} {C : Mat n}

/-- Compact support makes all continuous observables integrable against the density. -/
theorem integrable_mul_density (hk : HasCompactSupport f) (hi : Integrable f)
    {g : Vec n → ℝ} (hg : Continuous g) : Integrable (fun x => g x * f x) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right g f).trans (subset_tsupport f))).mp
  exact IntegrableOn.continuousOn_mul hg.continuousOn hi.integrableOn hk

/-- The entrywise second moments determine moments of any two linear forms. -/
theorem bilinear_moment (hk : HasCompactSupport f) (hi : Integrable f)
    (hC : ∀ i j, (∫ x, x i * x j * f x) / (∫ x, f x) = C i j) (u v : Vec n) :
    (∫ x, dotProduct u x * dotProduct v x * f x) / (∫ x, f x) =
      dotProduct u (C.mulVec v) := by
  have expand (w : Vec n) (g : Vec n → ℝ) (hg : Continuous g) :
      (∫ x, dotProduct w x * g x * f x) / (∫ x, f x) =
        ∑ i, w i * ((∫ x, x i * g x * f x) / (∫ x, f x)) := by
    have ht (i : Fin n) : Integrable (fun x => w i * (x i * (g x * f x))) := by
      simpa only [Pi.mul_apply, mul_assoc] using
        (integrable_mul_density hk hi ((continuous_apply i).mul hg)).const_mul (w i)
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => ht i), Finset.sum_div]
    simp_rw [integral_const_mul, mul_div_assoc]
  rw [expand u (fun x => dotProduct v x) (continuous_const.dotProduct continuous_id)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp_rw [show ∀ x : Vec n, x i * dotProduct v x = dotProduct v x * x i from
    fun _ => mul_comm _ _]
  rw [expand v (fun x => x i) (continuous_apply i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (v j)]
  simp_rw [show ∀ x : Vec n, x j * x i = x i * x j from fun _ => mul_comm _ _]
  exact congrArg (· * v j) (hC i j)

/-- A positive mass density cannot be supported on the zero set of a nonzero
linear form, since that hyperplane has zero volume. -/
theorem moment_posDef (hf : ∀ x, 0 ≤ f x) (hk : HasCompactSupport f)
    (hm : 0 < ∫ x, f x)
    (hC : ∀ i j, (∫ x, x i * x j * f x) / (∫ x, f x) = C i j) :
    C.PosDef := by
  have hi := Integrable.of_integral_ne_zero hm.ne'
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · show C.conjTranspose = C
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, ← hC]
    simp_rw [show ∀ x : Vec n, x j * x i = x i * x j from fun _ => mul_comm _ _]
  intro v hv
  rw [show star v = v from funext fun i => star_trivial (v i),
    ← bilinear_moment hk hi hC]
  simp_rw [← sq (dotProduct v _)]
  refine div_pos ?_ hm
  have hc : Continuous (fun x : Vec n => dotProduct v x ^ 2) :=
    (continuous_const.dotProduct continuous_id).pow 2
  apply (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (hf x))
    (integrable_mul_density hk hi hc)).mpr
  let l : Vec n →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ v
  have hker : LinearMap.ker l ≠ ⊤ := by
    intro heq
    have hv' : v ∈ LinearMap.ker l := heq.symm ▸ Submodule.mem_top
    exact hv (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hv'))
  have hnull := Measure.addHaar_submodule volume (LinearMap.ker l) hker
  have hpos : 0 < volume (Function.support f \ (LinearMap.ker l : Set (Vec n))) := by
    rw [measure_sdiff_null hnull]
    exact (integral_pos_iff_support_of_nonneg hf hi).mp hm
  refine hpos.trans_le (measure_mono ?_)
  exact fun x hx => mul_ne_zero (pow_ne_zero 2 (show dotProduct v x ≠ 0 from hx.2)) hx.1

/-- Linear change of variables on the whole space, including the Jacobian. -/
theorem integral_linear (A : Vec n ≃ₗ[ℝ] Vec n) (g : Vec n → ℝ) :
    (∫ y, g y) = |LinearMap.det A.toLinearMap| * ∫ x, g (A x) := by
  let L := A.toLinearMap.toContinuousLinearMap
  have hd (x : Vec n) (_ : x ∈ (univ : Set (Vec n))) : HasFDerivWithinAt A L univ x :=
    L.hasFDerivAt.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f' := fun _ => L) hd A.injective.injOn g
  rw [Set.image_univ, A.surjective.range_eq, setIntegral_univ, setIntegral_univ] at h
  simp only [smul_eq_mul, integral_const_mul] at h
  exact h

/-- Normalize the image law under an arbitrary invertible linear change of variables.
The transport identity holds for every real observable. -/
theorem transport (A : Vec n ≃ₗ[ℝ] Vec n) (hf : ∀ x, 0 ≤ f x)
    (hu : UpperSemicontinuous f) (he : ∀ x, f (-x) = f x)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hm : 0 < ∫ x, f x) :
    ∃ g : Vec n → ℝ, (∀ y, 0 ≤ g y) ∧ UpperSemicontinuous g ∧
      (∀ y, g (-y) = g y) ∧ ConcaveOn ℝ {y | 0 < g y} (fun y => Real.log (g y)) ∧
      (∫ y, g y) = 1 ∧ ∀ p : Vec n → ℝ,
        (∫ y, p y * g y) = (∫ x, p (A x) * f x) / (∫ x, f x) := by
  let k := (|LinearMap.det A.toLinearMap| * ∫ x, f x)⁻¹
  have hd : 0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr A.isUnit_det'.ne_zero
  have hk : 0 < k := inv_pos.mpr (mul_pos hd hm)
  let g := fun y => f (A.symm y) * k
  have trans (p : Vec n → ℝ) :
      (∫ y, p y * g y) = (∫ x, p (A x) * f x) / (∫ x, f x) := by
    rw [integral_linear A]
    simp only [g, LinearEquiv.symm_apply_apply, ← mul_assoc, integral_mul_const]
    unfold k
    field_simp
  refine ⟨g, fun y => mul_nonneg (hf _) hk.le, ?_, ?_, ?_, ?_, trans⟩
  · intro y b hb
    have h := hu.comp A.symm.continuous_of_finiteDimensional
    exact (h y (b / k) ((lt_div_iff₀ hk).mpr hb)).mono fun _ ht => (lt_div_iff₀ hk).mp ht
  · intro y
    simp only [g, map_neg, he]
  · have hs : {y | 0 < g y} = A.symm ⁻¹' {x | 0 < f x} := by
      ext y
      exact mul_pos_iff_of_pos_right hk
    rw [hs]
    refine ((hc.comp_linearMap A.symm.toLinearMap).add_const (Real.log k)).congr ?_
    intro y hy
    change Real.log (f (A.symm y)) + Real.log k = Real.log (f (A.symm y) * k)
    exact (Real.log_mul (show 0 < f (A.symm y) from hy).ne' hk.ne').symm
  · simpa only [one_mul, div_self hm.ne'] using trans (fun _ => 1)

open scoped MatrixOrder in
/-- Whiten with the inverse square root, retaining its inverse for the test matrix. -/
theorem whitening (hC : C.PosDef) :
    ∃ W S : Mat n, IsUnit W ∧ W * C * W.transpose = 1 ∧ S * W = 1 ∧ S * S.transpose = C := by
  let S := CFC.sqrt C
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have hu : IsUnit S := isUnit_of_mul_isUnit_left (hSS.symm ▸ hC.isUnit : IsUnit (S * S))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hfac : S * S.transpose = C := by
    rw [(Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq, hSS]
  refine ⟨S⁻¹, S, Matrix.isUnit_nonsing_inv_iff.mpr hu, ?_, Matrix.mul_nonsing_inv _ hd, hfac⟩
  rw [← hfac, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one]

/-- The transformed test represents the original quadratic form in whitened
coordinates. Cycling the trace accounts for both covariance factors. -/
theorem test_matrix {W S : Mat n} (hinv : S * W = 1) (hfac : S * S.transpose = C)
    (M : Mat n) (hM : M.IsSymm) :
    ∃ N : Mat n, N.IsSymm ∧ (∀ x, quad N (W.mulVec x) = quad M x) ∧
      (N * N).trace = (M * C * (M * C)).trace := by
  refine ⟨S.transpose * (M * S), ?_, ?_, ?_⟩
  · show (S.transpose * (M * S)).transpose = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      hM.eq, Matrix.mul_assoc]
  · intro x
    rw [quad, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x S W, hinv, Matrix.one_mulVec, quad]
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm S.transpose, ← hfac]
    simp only [Matrix.mul_assoc]

/-- Expand the centered square before dividing by the original mass. -/
theorem centered_moment (hk : HasCompactSupport f) (hm : 0 < ∫ x, f x)
    {p : Vec n → ℝ} (hp : Continuous p) :
    (∫ x, (p x - (∫ y, p y * f y) / (∫ y, f y)) ^ 2 * f x) / (∫ x, f x) =
      (∫ x, p x ^ 2 * f x) / (∫ x, f x) - ((∫ x, p x * f x) / (∫ x, f x)) ^ 2 := by
  let a := (∫ x, p x * f x) / (∫ x, f x)
  have hi := Integrable.of_integral_ne_zero hm.ne'
  have h₁ : Integrable (fun x => p x ^ 2 * f x) := integrable_mul_density hk hi (hp.pow 2)
  have h₂ : Integrable (fun x => 2 * a * (p x * f x)) :=
    (integrable_mul_density hk hi hp).const_mul _
  have h₃ : Integrable (fun x => a ^ 2 * f x) := hi.const_mul _
  have he (x : Vec n) : (p x - a) ^ 2 * f x =
      (p x ^ 2 * f x - 2 * a * (p x * f x)) + a ^ 2 * f x := by ring
  change (∫ x, (p x - a) ^ 2 * f x) / (∫ x, f x) = _ - a ^ 2
  simp_rw [he]
  have h₁₂ : Integrable (fun x => p x ^ 2 * f x - 2 * a * (p x * f x)) := h₁.sub h₂
  rw [integral_add h₁₂ h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
  unfold a
  field_simp
  ring

/-- Apply the published isotropic estimate in whitened coordinates and return
to the original, possibly unnormalized density. -/
theorem rawVariance (hp : Stationary.Inputs.QuadraticVariance) : Stationary.Amplify.RawVariance := by
  intro n hn f hf hu he hc hk hm C hC M hM
  obtain ⟨W, S, hw, hwhite, hinv, hfac⟩ := whitening (moment_posDef hf hk hm hC)
  let A := W.toLinearEquiv' hw.invertible
  have hA (x : Vec n) : A x = W.mulVec x := rfl
  obtain ⟨g, hg, hgu, hge, hgc, hgm, ht⟩ := transport A hf hu he hc hm
  have hiso (i j : Fin n) : (∫ y, y i * y j * g y) = if i = j then (1 : ℝ) else 0 := by
    rw [ht (fun y => y i * y j), ← Matrix.one_apply, ← hwhite, Matrix.mul_mul_apply,
      Matrix.transpose_transpose]
    exact bilinear_moment hk (Integrable.of_integral_ne_zero hm.ne') hC (W i) (W j)
  obtain ⟨N, hN, hq, htr⟩ := test_matrix hinv hfac M hM
  have h := hp hn g hg hgu hge hgc hgm hiso N hN
  have hmean : (∫ y, quad N y * g y) = (∫ x, quad M x * f x) / (∫ x, f x) := by
    rw [ht (quad N)]
    simp_rw [hA, hq]
  have hcont : Continuous (quad M) := by
    unfold quad Matrix.mulVec dotProduct
    fun_prop
  rw [hmean, ht (fun y => (quad N y - (∫ x, quad M x * f x) / (∫ x, f x)) ^ 2),
    htr, show (549 / 100 : ℝ) = 5.49 by norm_num] at h
  simp_rw [hA, hq] at h
  rwa [centered_moment hk hm hcont] at h

end Stationary.Raw
