-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Segments.ZonotopeCube
public import Stationary.One

@[expose] public section

/-!
# A cube plus one segment, decomposed into affine images of cubes

At a point of the sum take the least possible segment parameter. It is
either the left endpoint or is forced by one of the forward facets. The
corresponding images of open cubes are pairwise disjoint, and the full
closed images differ only by null sets, even for singular maps.
-/

noncomputable section

open Set MeasureTheory Filter Topology Segments

namespace Stationary.One

variable {n : ℕ}

def dirMass (w : Vec n) : ℝ := ∑ i, |w i|

def dirWeights (w : Vec n) : Vec n := fun i => |w i| / dirMass w

theorem dirMass_nonneg (w : Vec n) : 0 ≤ dirMass w :=
  Finset.sum_nonneg fun i _ => abs_nonneg (w i)

theorem dirMass_pos {w : Vec n} (hw : w ≠ 0) : 0 < dirMass w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩

theorem dirWeights_nonneg (w : Vec n) (i : Fin n) : 0 ≤ dirWeights w i :=
  div_nonneg (abs_nonneg _) (dirMass_nonneg w)

theorem sum_dirWeights {w : Vec n} (hw : w ≠ 0) : ∑ i, dirWeights w i = 1 := by
  simp only [dirWeights, ← Finset.sum_div]
  exact div_self (dirMass_pos hw).ne'

theorem dirWeights_pos_iff {w : Vec n} {i : Fin n} : 0 < dirWeights w i ↔ w i ≠ 0 := by
  constructor
  · intro h he
    simp [dirWeights, he] at h
  · intro h
    exact div_pos (abs_pos.mpr h) (dirMass_pos fun e => h (by simp [e]))

namespace Cube

/-- Unit segment parameter, with the length already absorbed into `v`. -/
def body (v : Vec n) := addSegment (cube n) v 1

def face (a : ℝ) : ℝ := if a < 0 then -1 else 1

theorem face_sq (a : ℝ) : face a ^ 2 = 1 := by
  unfold face
  split <;> norm_num

theorem face_mem (a : ℝ) : face a ∈ Icc (-1 : ℝ) 1 := by
  unfold face
  split <;> constructor <;> norm_num

/-- The coordinate lower bound on the segment parameter.
A zero coordinate imposes no additional constraint. -/
def bound (a x : ℝ) := if a = 0 then -1 else (x - face a) / a


theorem bound_le {a x r : ℝ} (hr : -1 ≤ r) (hx : x - r * a ∈ Icc (-1 : ℝ) 1) :
    bound a x ≤ r := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [bound, ite_eq_right ha.ne, face, ite_eq_left ha, div_le_iff_of_neg ha]
    linarith [hx.1]
  · simpa [bound, ha] using hr
  · rw [bound, ite_eq_right ha.ne', face, ite_eq_right ha.not_gt, div_le_iff₀ ha]
    linarith [hx.2]

theorem bound_feasible {a x r s : ℝ} (hs : bound a x ≤ s) (hsr : s ≤ r)
    (hx : x - r * a ∈ Icc (-1 : ℝ) 1) : x - s * a ∈ Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [bound, ite_eq_right ha.ne, face, ite_eq_left ha, div_le_iff_of_neg ha] at hs
    exact ⟨by linarith, by linarith [hx.2, mul_le_mul_of_nonpos_right hsr ha.le]⟩
  · simpa [ha] using hx
  · rw [bound, ite_eq_right ha.ne', face, ite_eq_right ha.not_gt, div_le_iff₀ ha] at hs
    exact ⟨by linarith [hx.1, mul_le_mul_of_nonneg_right hsr ha.le], by linarith⟩

theorem bound_tight {a x : ℝ} (h : bound a x ≠ -1) :
    x - bound a x * a = face a := by
  by_cases ha : a = 0
  · simp [bound, ha] at h
  · rw [bound, ite_eq_right ha, div_mul_cancel₀ _ ha]
    ring

/-- The base is indexed by `none`, each forward facet by its coordinate. -/
def tileMap (v : Vec n) : Option (Fin n) → Vec n → Vec n
  | none, y => y + -v
  | some i, y => Function.update y i (face (v i)) + y i • v

def tile (v : Vec n) (i : Option (Fin n)) : Set (Vec n) := tileMap v i '' cube n

theorem tile_subset (v : Vec n) (i : Option (Fin n)) : tile v i ⊆ body v := by
  rintro _ ⟨y, hy, rfl⟩
  cases i with
  | none => exact ⟨y, hy, -1, ⟨le_rfl, by norm_num⟩, by simp [tileMap]⟩
  | some i =>
    refine ⟨Function.update y i (face (v i)), Zono.mem_cube.mpr ?_, y i, Zono.mem_cube.mp hy i, rfl⟩
    intro j
    by_cases hj : j = i
    · subst j
      simpa using face_mem (v i)
    · simpa [hj] using Zono.mem_cube.mp hy j

theorem exists_tile {v x : Vec n} (hx : x ∈ body v) : ∃ i, x ∈ tile v i := by
  obtain ⟨y, hy, r, hr, hxy⟩ := hx
  have hcoord (i : Fin n) : x i - r * v i ∈ Icc (-1 : ℝ) 1 := by
    simpa [hxy] using Zono.mem_cube.mp hy i
  let S := insert (-1 : ℝ) (Finset.univ.image fun i => bound (v i) (x i))
  have hS : S.Nonempty := ⟨-1, Finset.mem_insert_self ..⟩
  let s := S.max' hS
  have hs : s ∈ S := Finset.max'_mem S hS
  have h0 : -1 ≤ s := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have h1 (i : Fin n) : bound (v i) (x i) ≤ s :=
    Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun j => bound (v j) (x j)) (Finset.mem_univ i)))
  have hsr : s ≤ r := by
    apply Finset.max'_le
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hr.1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact bound_le hr.1 (hcoord i)
  let z := x - s • v
  have hz : z ∈ cube n :=
    Zono.mem_cube.mpr fun i => bound_feasible (h1 i) hsr (hcoord i)
  have he : z + s • v = x := sub_add_cancel _ _
  by_cases hb : s = -1
  · exact ⟨none, z, hz, by simpa [tileMap, hb] using he⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hs).resolve_left hb)
  have hzi : z i = face (v i) := by
    change x i - s * v i = _
    rw [← hi]
    exact bound_tight (hi ▸ hb)
  refine ⟨some i, Function.update z i s, Zono.mem_cube.mpr ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa using (show s ∈ Icc (-1 : ℝ) 1 from ⟨h0, hsr.trans hr.2⟩)
    · simpa [hj] using Zono.mem_cube.mp hz j
  · simpa [tileMap, ← hzi] using he

/-- Strict parameters give disjoint tiles, including at zero coordinates. -/
def openCube (n : ℕ) : Set (Vec n) := Set.univ.pi fun _ => Ioo (-1 : ℝ) 1

theorem openCube_coord {x : Vec n} (hx : x ∈ openCube n) (i : Fin n) :
    x i ∈ Ioo (-1 : ℝ) 1 := hx i (mem_univ _)

theorem face_lt {a x s r : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (he : x + r * a = face a + s * a) : s < r := by
  by_contra! h
  unfold face at he
  split at he
  · next ha => linarith [hx.1, mul_le_mul_of_nonpos_right h ha.le]
  · next ha => linarith [hx.2, mul_le_mul_of_nonneg_right h (le_of_not_gt ha)]

theorem base_disjoint (v : Vec n) (i : Fin n) :
    Disjoint (tileMap v none '' openCube n) (tileMap v (some i) '' openCube n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hi := congrFun he.symm i
  simp only [tileMap, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Function.update_self] at hi
  have h := face_lt (r := -1) (openCube_coord hx i) (by simpa using hi :
    x i + -1 * v i = face (v i) + y i * v i)
  exact (openCube_coord hy i).1.asymm h

theorem facet_disjoint (v : Vec n) {i j : Fin n} (hne : i ≠ j) :
    Disjoint (tileMap v (some i) '' openCube n) (tileMap v (some j) '' openCube n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hi := congrFun he i
  have hj := congrFun he.symm j
  simp only [tileMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne hne, Function.update_of_ne hne.symm] at hi hj
  exact (face_lt (openCube_coord hy i) hi).asymm (face_lt (openCube_coord hx j) hj)

theorem tiles_disjoint (v : Vec n) {i j : Option (Fin n)} (hne : i ≠ j) :
    Disjoint (tileMap v i '' openCube n) (tileMap v j '' openCube n) := by
  cases i <;> cases j
  · exact (hne rfl).elim
  · exact base_disjoint _ _
  · exact (base_disjoint _ _).symm
  · exact facet_disjoint _ (fun he => hne (congrArg some he))

def linearPart (v : Vec n) : Option (Fin n) → Mat n
  | none => 1
  | some i => (1 : Mat n).updateCol i v

def offset (v : Vec n) : Option (Fin n) → Vec n
  | none => -v
  | some i => Pi.single i (face (v i))

theorem det_some (v : Vec n) (i : Fin n) : (linearPart v (some i)).det = v i := by
  rw [linearPart, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem mulVec_some (v y : Vec n) (i k : Fin n) :
    (linearPart v (some i)).mulVec y k = (if k = i then 0 else y k) + y i * v k := by
  have h (j : Fin n) : linearPart v (some i) k j * y j =
      (if j = k then (if k = i then 0 else y k) else 0) +
      (if j = i then y i * v k else 0) := by
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i <;> simp [linearPart, hki, Ne.symm, mul_comm]
    · by_cases hjk : j = k
      · subst j
        simp [linearPart, hji]
      · simp [linearPart, hji, hjk, Ne.symm hjk]
  simp only [Matrix.mulVec, dotProduct, h, Finset.sum_add_distrib]
  simp

theorem tileMap_affine (v : Vec n) (i : Option (Fin n)) (y : Vec n) :
    tileMap v i y = (linearPart v i).mulVecLin y + offset v i := by
  cases i with
  | none => simp [tileMap, linearPart, offset]
  | some i =>
    ext k
    simp only [tileMap, offset, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.coe_mulVecLin, mulVec_some, Pi.single_apply]
    by_cases h : k = i <;> simp [h, add_comm]

theorem tile_compact (v : Vec n) (i : Option (Fin n)) : IsCompact (tile v i) := by
  unfold tile
  refine (show IsCompact (cube n) from isCompact_Icc).image ?_
  rw [funext (tileMap_affine v i)]
  exact (linearPart v i).mulVecLin.continuous_of_finiteDimensional.add continuous_const

theorem affine_image_volume (M : Mat n) (d : Vec n) (S : Set (Vec n)) :
    volume ((fun y => M.mulVecLin y + d) '' S) =
      ENNReal.ofReal |M.det| * volume S := by
  rw [show (fun y => M.mulVecLin y + d) '' S = (· + d) '' (M.mulVecLin '' S)
        from (Set.image_image (· + d) M.mulVecLin S).symm,
    image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    Matrix.det_mulVecLin]

theorem tile_ae_eq (v : Vec n) (i : Option (Fin n)) :
    tile v i =ᵐ[volume] (tileMap v i '' openCube n) := by
  have he : openCube n =ᵐ[volume] cube n := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have h (S : Set (Vec n)) (hS : volume S = 0) : volume (tileMap v i '' S) = 0 := by
    rw [funext (tileMap_affine v i), affine_image_volume, hS, mul_zero]
  apply ae_eq_set.mpr
  constructor
  · refine measure_mono_null ?_ (h _ (ae_eq_set.mp he).2)
    rintro _ ⟨⟨x, hx, rfl⟩, hneg⟩
    exact ⟨x, ⟨hx, fun h' => hneg ⟨x, h', rfl⟩⟩, rfl⟩
  · refine measure_mono_null ?_ (h _ (ae_eq_set.mp he).1)
    rintro _ ⟨⟨x, hx, rfl⟩, hneg⟩
    exact ⟨x, ⟨hx, fun h' => hneg ⟨x, h', rfl⟩⟩, rfl⟩

/-- The closed tiles partition almost everywhere, with no exceptions for zero minors. -/
theorem indicator_eq (v : Vec n) (f : Vec n → ℝ) :
    (body v).indicator f =ᵐ[volume] fun x => ∑ i, (tile v i).indicator f x := by
  classical
  filter_upwards [ae_all_iff.mpr (tile_ae_eq v)] with x hx
  by_cases h : x ∈ body v
  · obtain ⟨i, hi⟩ := exists_tile h
    rw [indicator_of_mem h, Finset.sum_eq_single i, indicator_of_mem hi]
    · intro j _ hji
      apply indicator_of_notMem
      intro hj
      exact Set.disjoint_left.mp (tiles_disjoint v hji)
        ((hx j).mp hj)
        ((hx i).mp hi)
    · simp
  · rw [indicator_of_notMem h]
    exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem
      (fun hi => h (tile_subset v i hi)) _).symm

theorem body_compact (v : Vec n) : IsCompact (body v) := by
  have h : body v = ⋃ i, tile v i := by
    ext x
    rw [mem_iUnion]
    exact ⟨exists_tile, fun ⟨i, hi⟩ => tile_subset v i hi⟩
  rw [h]
  exact isCompact_iUnion (tile_compact v)

theorem integral_eq_sum (v : Vec n) {f : Vec n → ℝ} (hf : Continuous f) :
    (∫ x in body v, f x) = ∑ i, ∫ x in tile v i, f x := by
  have hi (i) : IntegrableOn f (tile v i) volume :=
    hf.continuousOn.integrableOn_compact (tile_compact v i)
  rw [← integral_indicator (body_compact v).measurableSet, integral_congr_ae (indicator_eq v f),
    integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_indicator (tile_compact v i).measurableSet
  · exact fun i _ => (hi i).integrable_indicator (tile_compact v i).measurableSet

/-- Change of variables in a tile. The singular case is a null image. -/
theorem integral_tile (v : Vec n) (i : Option (Fin n)) (f : Vec n → ℝ) :
    (∫ x in tile v i, f x) = |(linearPart v i).det| * ∫ y in cube n, f (tileMap v i y) := by
  let M := linearPart v i
  let d := offset v i
  have h : tile v i = (· + d) '' (M.mulVecLin '' cube n) := by
    rw [tile, funext (tileMap_affine v i), image_image]
  by_cases hM : M.det = 0
  · have hz : volume (tile v i) = 0 := by
      rw [tile, funext (tileMap_affine v i), affine_image_volume, show (linearPart v i).det = 0
        from hM, abs_zero, ENNReal.ofReal_zero, zero_mul]
    rw [setIntegral_measure_zero _ hz, show (linearPart v i).det = 0 from hM,
      abs_zero, zero_mul]
  have hdet : LinearMap.det M.mulVecLin ≠ 0 := by rwa [Matrix.det_mulVecLin]
  let A := M.mulVecLin.equivOfDetNeZero hdet
  rw [h, (measurePreserving_add_right volume d).setIntegral_image_emb
      (MeasurableEquiv.addRight d).measurableEmbedding f (M.mulVecLin '' cube n)]
  change (∫ x in A '' cube n, f (x + d)) = _
  rw [Zono.integral_linear A (show IsCompact (cube n) from isCompact_Icc), funext (tileMap_affine v i)]
  change |LinearMap.det M.mulVecLin| * _ = _
  rw [Matrix.det_mulVecLin]
  rfl

theorem integral_body (v : Vec n) {f : Vec n → ℝ} (hf : Continuous f) :
    (∫ x in body v, f x) =
      (∫ y in cube n, f (y + -v)) + ∑ i, |v i| * ∫ y in cube n, f (tileMap v (some i) y) := by
  rw [integral_eq_sum v hf, Fintype.sum_option]
  simp only [integral_tile, det_some, show linearPart v none = 1 by rfl,
    Matrix.det_one, abs_one, one_mul, show ∀ y, tileMap v none y = y + -v by intro; rfl]

theorem volume_body (v : Vec n) : volume.real (body v) = 2 ^ n * (1 + dirMass v) := by
  have h := integral_body v (continuous_const (y := (1 : ℝ)))
  simpa [Zono.volume_cube, ← Finset.sum_mul, dirMass, mul_add, mul_comm] using h

end Cube
end Stationary.One
