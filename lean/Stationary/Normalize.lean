-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Definitions
public import Segments.Vertical
public import Segments.Geometry

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

open Chord

variable {h : ℕ}

def tailMatrix (h : ℕ) : Matrix (Fin h) (Fin (h+1)) ℝ :=
  Matrix.of fun i j => if i.succ = j then 1 else 0

@[simp] theorem tailMatrix_mul (x : Vec (h+1)) :
    (tailMatrix h).mulVec x = x ∘ Fin.succ := by
  ext i
  simp [tailMatrix, Matrix.mulVec, dotProduct]

theorem tailProjection (h : ℕ) : Projection (vertical h) (tailMatrix h) := by
  constructor
  · rw [tailMatrix_mul]
    ext i
    simp [vertical]
  · ext i j
    simp [tailMatrix, Matrix.mul_apply, Matrix.one_apply]

theorem vertical_unit (h : ℕ) : normSq (vertical h) = 1 := by
  simp [normSq, vertical, dotProduct, Pi.single_apply]

theorem vertical_ne (h : ℕ) : vertical h ≠ 0 := by
  intro he
  simpa [he, normSq] using vertical_unit h

def along (V : Set (Vec (h+1))) (hc : IsCompact V) (hv : Convex ℝ V)
    (hs : ∀ x, x ∈ V ↔ -x ∈ V) : Family h :=
  ⟨V, vertical h, tailMatrix h, hc, hv, hs, vertical_ne h, tailProjection h⟩

theorem base_along (V : Set (Vec (h+1))) (hc : IsCompact V) (hv : Convex ℝ V)
    (hs : ∀ x, x ∈ V ↔ -x ∈ V) : (along V hc hv hs).B = base V := by
  unfold Family.B along base
  simp only [tailMatrix_mul]

namespace Family

variable (F : Family h) {b : ℝ}

theorem body (hr : F.regular b) : Body (F.K b) :=
  segmentBody F.compact F.convex F.symm hr.2

theorem project_K (hb : 0 ≤ b) : F.P.mulVec '' F.K b = F.B := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, t, _, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, F.projection.1, smul_zero, add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x, hx, 0, ⟨neg_nonpos.mpr hb, hb⟩, by simp⟩, rfl⟩

theorem prism_eq (hb : 0 ≤ b) (hp : Prism (F.K b) F.w) : F.value b = iso F.B :=
  (Zono.iso_prism hp F.projection).trans (congrArg iso (F.project_K hb))

theorem fraction_mem (hr : F.regular b) : F.fraction b ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg measureReal_nonneg (F.body hr).vol_pos.le,
    (div_le_iff₀ (F.body hr).vol_pos).mpr ?_⟩
  rw [one_mul]
  exact measureReal_mono (fun x hx => ⟨x, hx, 0,
    ⟨neg_nonpos.mpr hr.1.le, hr.1.le⟩, by simp⟩) (F.body hr).compact.measure_lt_top.ne

/-- Vertical, identity-covariance coordinates preserve the volume fraction,
the quotient invariant and the entire curve up to a positive change of scale. -/
theorem normalize (hs : F.stationary b) :
    ∃ (G : Family h) (c : ℝ), 0 < c ∧ G.w = vertical h ∧ G.P = tailMatrix h ∧
      G.stationary (b*c) ∧ cov (G.K (b*c)) = 1 ∧ G.fraction (b*c) = F.fraction b ∧
      iso G.B = iso F.B ∧ (∀ t, G.value (t*c) = F.value t) ∧
      (Prism (G.K (b*c)) G.w → Prism (F.K b) F.w) := by
  obtain ⟨k,u,hk,hu,hwu⟩ := Zono.unit F.ne
  have hK := F.body hs.1
  obtain ⟨A,d,hd,ha,hw⟩ := whiten_vertical hK hu
  let c := k*d
  have hc : 0 < c := mul_pos hk hd
  have he : A F.w = c • vertical h := by rw [hwu, map_smul, ha, smul_smul]; rfl
  have him (t : ℝ) := segmentImage hc he F.V t
  have hsymm (y) : y ∈ A '' F.V ↔ -y ∈ A '' F.V := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (F.symm x).mp hx, map_neg A x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, (F.symm x).mp hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  let G := along (A '' F.V) (F.compact.image A.toContinuousLinearEquiv.continuous)
    (F.convex.linear_image A.toLinearMap) hsymm
  have him' (t) : A '' F.K t = G.K (t*c) := him t
  refine ⟨G, c, hc, rfl, rfl, ⟨⟨mul_pos hs.1.1 hc, ?_⟩,
    stationaryImage F.compact hc he hs.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← him']
    exact (hK.linear_image A).full
  · rwa [← him']
  · unfold fraction
    change volume.real (A '' F.V) / volume.real (G.K (b*c)) = _
    rw [← him', Zono.volume_linear A F.compact, Zono.volume_linear A hK.compact,
      mul_div_mul_left _ _ (abs_ne_zero.mpr A.isUnit_det'.ne_zero)]
  · rw [show G.B = base (A '' F.V) from base_along ..,
      iso_base_linear_image F.projection hc he F.compact hs.1.1.le]
    exact congrArg iso (F.project_K hs.1.1.le)
  · intro t
    rw [value, ← him']
    exact Zono.iso_linear A (Zono.compact_segment F.compact F.w t)
  · rw [← him']
    exact prismPullback hc he

end Family

theorem noReversal_of_oneExtra (one : OneExtra) : NoReversal := by
  intro h m _ hm F hg b hstat
  rcases one hm F hg ⟨b, hstat.1⟩ with hp | ⟨t, _, huniq, hlt, _⟩
  · exact (F.prism_eq hstat.1.1.le (hp b hstat.1.1)).le
  · rw [huniq b hstat]
    exact hlt.le

/-- A concrete full-dimensional summand, with genuine positive volume. -/
theorem cube_witness (h : ℕ) :
    ∃ F : Family h, Body F.V ∧ F.regular 1 ∧ iso F.V = 1 ∧ iso F.B = 1 := by
  let C := cube_body (h+1)
  let F := along _ C.compact C.convex C.symm
  refine ⟨F, C, ⟨zero_lt_one, C.full.mono (interior_mono ?_)⟩, Zono.iso_cube _, ?_⟩
  · exact fun x hx => ⟨x, hx, 0, by norm_num, by simp⟩
  · have he : F.B = cube h := by
      rw [show F.B = base (cube (h+1)) from base_along ..]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Zono.mem_cube.mpr fun i => Zono.mem_cube.mp hy i.succ
      · intro hx
        refine ⟨Fin.cons (α := fun _ => ℝ) 0 x, Zono.mem_cube.mpr ?_, ?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => norm_num
          | succ j => simpa using Zono.mem_cube.mp hx j
        · ext i
          simp
    rw [he, Zono.iso_cube]

end Stationary
