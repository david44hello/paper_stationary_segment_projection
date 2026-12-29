-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Stationary.OneCubeFamily
public import Stationary.OneCubeMinors

@[expose] public section

/-!
# Pulling back a parallelepiped to the cube

Use the unscaled inverse image of the direction, so that the length variable
is unchanged. The endpoint comparison uses the ray limit in the original
family and therefore needs no choice of projection in the cube coordinates.
-/

noncomputable section
open Set Segments

namespace Stationary.One

variable {h : ℕ} (F : Family h) {A : Vec (h + 1) ≃ₗ[ℝ] Vec (h + 1)}

theorem cube_direction_ne (A : Vec (h + 1) ≃ₗ[ℝ] Vec (h + 1)) : A.symm F.w ≠ 0 :=
  fun he => F.ne (A.symm.injective (he.trans (map_zero A.symm).symm))

theorem pullback_cube_image (hV : F.V = A '' cube (h + 1)) (t : ℝ) :
    A.symm '' F.K t = addSegment (cube (h + 1)) (A.symm F.w) t := by
  have he : A.symm F.w = (1 : ℝ) • A.symm F.w := (one_smul _ _).symm
  rw [Family.K, Chord.segmentImage one_pos he, hV, image_image, mul_one]
  simp

theorem value_of_cube_image (hV : F.V = A '' cube (h + 1)) (t : ℝ) :
    F.value t = iso (addSegment (cube (h + 1)) (A.symm F.w) t) := by
  rw [← pullback_cube_image F hV t]
  exact (Zono.iso_linear A.symm (Zono.compact_segment F.compact F.w t)).symm

theorem prism_of_cube_image (hV : F.V = A '' cube (h + 1)) {t : ℝ}
    (hp : Prism (addSegment (cube (h + 1)) (A.symm F.w) t) (A.symm F.w)) :
    Prism (F.K t) F.w := by
  rw [← pullback_cube_image F hV t] at hp
  exact Chord.prismPullback one_pos
    (show A.symm F.w = (1 : ℝ) • A.symm F.w from (one_smul _ _).symm) hp

/-- Formula for the actual quotient, via the length limit of the original family. -/
theorem iso_quotient_of_cube_image (hV : F.V = A '' cube (h + 1)) :
    iso F.B = minorSum (dirWeights (A.symm F.w)) :=
  iso_quotient_of_cube F (cube_direction_ne F A) fun t _ => value_of_cube_image F hV t

/-- Proposition 6.1 when the deletion is an invertible image of the cube. -/
theorem oneExtra_of_cube_image (hV : F.V = A '' cube (h + 1)) :
    (∀ t > 0, Prism (F.K t) F.w) ∨
      ∃ b, F.stationary b ∧ (∀ t, F.stationary t → t = b) ∧ F.value b < iso F.B ∧
        ∀ t, 0 < t → t ≠ b → F.value b < F.value t :=
  oneExtra_of_cube F (cube_direction_ne F A)
    (fun t _ => value_of_cube_image F hV t) (fun _ _ => prism_of_cube_image F hV)

theorem oneExtra_of_parallelepiped (hV : Parallelepiped F.V) :
    (∀ t > 0, Prism (F.K t) F.w) ∨
      ∃ b, F.stationary b ∧ (∀ t, F.stationary t → t = b) ∧ F.value b < iso F.B ∧
        ∀ t, 0 < t → t ≠ b → F.value b < F.value t := by
  obtain ⟨A, hA⟩ := hV
  exact oneExtra_of_cube_image F hA

theorem no_reversal_of_cube_image (hV : F.V = A '' cube (h + 1)) {b : ℝ} (hb : F.stationary b) :
    F.value b ≤ iso F.B ∧
      (F.value b = iso F.B ↔ ∀ i j, A.symm F.w i ≠ 0 → A.symm F.w j ≠ 0 → i = j) :=
  no_reversal_of_cube F (cube_direction_ne F A) (fun t _ => value_of_cube_image F hV t) hb

theorem no_reversal_of_parallelepiped (hV : Parallelepiped F.V) {b : ℝ} (hb : F.stationary b) :
    F.value b ≤ iso F.B := by
  obtain ⟨A, hA⟩ := hV
  exact (no_reversal_of_cube_image F hA hb).1

end Stationary.One

