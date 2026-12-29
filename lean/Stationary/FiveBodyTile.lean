-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Segments.ZonotopeCube

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Segments Matrix
namespace Stationary.FiveBody

/-! We use closed parallelotopes. The integral formulas include singular
matrices, so the same tiling works when some lengths vanish. -/

def tile (M : Mat 3) (p : Vec 3) : Set (Vec 3) :=
  (fun a => M *ᵥ a + p) '' cube 3

theorem tile_image (M : Mat 3) (p : Vec 3) :
    tile M p = (· + p) '' (M.mulVecLin '' cube 3) := by
  rw [image_image]
  rfl

theorem tile_compact (M : Mat 3) (p : Vec 3) : IsCompact (tile M p) := by
  rw [tile_image]
  exact ((show IsCompact (cube 3) from isCompact_Icc).image
    M.mulVecLin.continuous_of_finiteDimensional).image (continuous_id.add continuous_const)

theorem tile_convex (M : Mat 3) (p : Vec 3) : Convex ℝ (tile M p) := by
  rw [tile_image]
  simpa only [add_comm p] using
    ((show Convex ℝ (cube 3) from convex_Icc _ _).linear_image M.mulVecLin).translate p

theorem lin_null {M : Mat 3} (hm : M.det = 0) :
    volume (M.mulVecLin '' cube 3) = 0 := by
  rw [Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, hm]
  simp

theorem lin_vol (M : Mat 3) :
    volume.real (M.mulVecLin '' cube 3) = |M.det| * 8 := by
  rw [Measure.real_def, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real_def,
    Zono.volume_cube]
  norm_num

theorem tile_integral (M : Mat 3) (p : Vec 3) (f : Vec 3 → ℝ) :
    (∫ x in tile M p, f x) = ∫ x in M.mulVecLin '' cube 3, f (x + p) := by
  rw [tile_image]
  exact (measurePreserving_add_right volume p).setIntegral_image_emb
    (MeasurableEquiv.addRight p).measurableEmbedding f _

theorem tile_volume (M : Mat 3) (p : Vec 3) :
    volume.real (tile M p) = |M.det| * 8 := by
  simpa [lin_vol] using tile_integral M p (fun _ => 1)

theorem tile_interior {M : Mat 3} {p y : Vec 3} (hy : y ∈ interior (tile M p)) :
    M.det ≠ 0 ∧ ∃ a : Vec 3, (∀ i, a i ∈ Ioo (-1 : ℝ) 1) ∧ M *ᵥ a + p = y := by
  have hm : M.det ≠ 0 := by
    intro h
    have hv := (isOpen_interior.measure_pos volume ⟨_, hy⟩).trans_le
      (measure_mono interior_subset)
    have h' := ENNReal.toReal_pos hv.ne' (tile_compact M p).measure_lt_top.ne
    rw [← Measure.real_def, tile_volume, h] at h'
    simp at h'
  refine ⟨hm, ?_⟩
  have hd : IsUnit M.mulVecLin.det := by rwa [Matrix.det_mulVecLin, isUnit_iff_ne_zero]
  let A := LinearMap.equivOfIsUnitDet hd
  have he : A.toLinearMap = M.mulVecLin := LinearMap.coe_equivOfIsUnitDet hd
  rw [tile_image, ← he] at hy
  change y ∈ interior ((Homeomorph.addRight p) ''
    (A.toContinuousLinearEquiv.toHomeomorph '' cube 3)) at hy
  rw [← Homeomorph.image_interior, ← Homeomorph.image_interior] at hy
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hy
  refine ⟨a, ?_, ?_⟩
  · rw [cube, ← pi_univ_Icc, interior_pi_set (finite_univ)] at ha
    intro i
    simpa [interior_Icc] using ha i (mem_univ i)
  · change M.mulVecLin a + p = A.toLinearMap a + p
    rw [he]

theorem lin_mean (M : Mat 3) (i : Fin 3) :
    (∫ x in M.mulVecLin '' cube 3, x i) = 0 := by
  let S := M.mulVecLin '' cube 3
  have h : Neg.neg '' S = S := by
    have h₁ : ∀ x ∈ S, -x ∈ S := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨-a, Zono.mem_cube.mpr ?_, map_neg _ _⟩
      intro k
      obtain ⟨h₁, h₂⟩ := Zono.mem_cube.mp ha k
      simp only [Pi.neg_apply, mem_Icc]
      constructor <;> linarith
    exact Set.Subset.antisymm (image_subset_iff.mpr h₁)
      (fun x hx => ⟨-x, h₁ x hx, neg_neg _⟩)
  have hi := (Measure.measurePreserving_neg (volume : Measure (Vec 3))).setIntegral_image_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun x => x i) S
  rw [h] at hi
  simp only [Pi.neg_apply, integral_neg] at hi
  change (∫ x in S, x i) = 0
  linarith

theorem lin_moment (M : Mat 3) (i j : Fin 3) :
    (∫ x in M.mulVecLin '' cube 3, x i * x j) = |M.det| * 8 * ((M * Mᵀ) i j / 3) := by
  by_cases hm : M.det = 0
  · rw [setIntegral_measure_zero _ (lin_null hm), hm]
    simp
  have hd : IsUnit M.mulVecLin.det := by rwa [Matrix.det_mulVecLin, isUnit_iff_ne_zero]
  let A := LinearMap.equivOfIsUnitDet hd
  have he : A.toLinearMap = M.mulVecLin := LinearMap.coe_equivOfIsUnitDet hd
  have hc := Zono.cov_linear A (show IsCompact (cube 3) from isCompact_Icc)
  change cov (A.toLinearMap '' cube 3) = _ at hc
  rw [he, Matrix.toMatrix'_mulVecLin, Zono.cov_cube, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul] at hc
  have hij := congrArg (fun N : Mat 3 => N i j) hc
  simp only [cov, Matrix.of_apply, avg, lin_vol, Matrix.smul_apply, smul_eq_mul] at hij
  rw [div_eq_iff (by positivity)] at hij
  rw [hij]
  ring

theorem tile_moment (M : Mat 3) (p : Vec 3) (i j : Fin 3) :
    (∫ x in tile M p, x i * x j) =
      |M.det| * 8 * ((M * Mᵀ) i j / 3 + p i * p j) := by
  let S := M.mulVecLin '' cube 3
  have hc : IsCompact S :=
    (show IsCompact (cube 3) from isCompact_Icc).image M.mulVecLin.continuous_of_finiteDimensional
  have h₁ : IntegrableOn (fun x => x i * x j) S volume :=
    ((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact hc
  have h₂ : IntegrableOn (fun x => x i * p j) S volume :=
    ((continuous_apply i).mul continuous_const).continuousOn.integrableOn_compact hc
  have h₃ : IntegrableOn (fun x => p i * x j) S volume :=
    (continuous_const.mul (continuous_apply j)).continuousOn.integrableOn_compact hc
  have h₄ : IntegrableOn (fun _ => p i * p j) S volume :=
    integrableOn_const hc.measure_lt_top.ne
  rw [tile_integral]
  simp only [Pi.add_apply, add_mul, mul_add]
  have h₁₃ : IntegrableOn (fun x => x i * x j + p i * x j) S volume := h₁.add h₃
  have h₂₄ : IntegrableOn (fun x => x i * p j + p i * p j) S volume := h₂.add h₄
  rw [integral_add h₁₃ h₂₄, integral_add h₁ h₃, integral_add h₂ h₄]
  dsimp only [S]
  rw [integral_mul_const, integral_const_mul, lin_mean, lin_mean, lin_moment,
    setIntegral_const, lin_vol, smul_eq_mul]
  ring

theorem integral_tiles {ι : Type*} [Fintype ι] {S : Set (Vec 3)}
    (M : ι → Mat 3) (p : ι → Vec 3) (hcover : S = ⋃ i, tile (M i) (p i))
    (hsep : ∀ i j, ∀ y ∈ interior (tile (M i) (p i)),
      y ∈ interior (tile (M j) (p j)) → i = j)
    {f : Vec 3 → ℝ} (hf : Continuous f) :
    (∫ x in S, f x) = ∑ i, ∫ x in tile (M i) (p i), f x := by
  let T := fun i => tile (M i) (p i)
  have hi (i) : interior (T i) =ᵐ[volume] T i :=
    interior_ae_eq_of_null_frontier ((tile_convex _ _).addHaar_frontier _)
  have hu : (⋃ i, interior (T i)) =ᵐ[volume] S := by
    rw [hcover]
    filter_upwards [ae_all_iff.mpr hi] with x hx
    change (x ∈ ⋃ i, interior (T i)) ↔ x ∈ ⋃ i, T i
    simp only [mem_iUnion]
    exact exists_congr hx
  rw [← setIntegral_congr_set hu, integral_iUnion_fintype
    (fun _ => isOpen_interior.measurableSet)]
  · exact Finset.sum_congr rfl fun i _ => setIntegral_congr_set (hi i)
  · exact fun i j hij => Set.disjoint_left.mpr fun y hy hz => hij (hsep i j y hy hz)
  · exact fun _ => (hf.continuousOn.integrableOn_compact
      (tile_compact _ _)).mono_set interior_subset

end Stationary.FiveBody
