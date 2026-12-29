-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Stationary.OneCube

@[expose] public section

/-!
# The two alternatives for the cube

When the direction is supported on a single coordinate, the zero slice in
that coordinate is an explicit prism base. In all other nonzero directions
the determinant has a unique strict minimum.
-/

noncomputable section

open Set Filter Topology Segments
open scoped Pointwise

namespace Stationary.One

variable {n : ℕ}

/-- The geometric prism in the case of a coordinate direction. -/
theorem prism_cube_coordinate {w : Vec n} {i : Fin n} (hi : w i ≠ 0)
    (hoff : ∀ j, j ≠ i → w j = 0) {t : ℝ} (ht : 0 ≤ t) :
    Prism (addSegment (cube n) w t) w := by
  let S := cube n ∩ {x : Vec n | x i = 0}
  let l : Vec n →ₗ[ℝ] ℝ := (w i)⁻¹ • LinearMap.proj i
  let a := 1 / |w i|
  have ha : 0 < a := one_div_pos.mpr (abs_pos.mpr hi)
  refine ⟨S, l, a + t, ?_, ?_, ?_, ?_, add_pos_of_pos_of_nonneg ha ht, ?_⟩
  · exact (show IsCompact (cube n) from isCompact_Icc).inter_right
      (isClosed_eq (continuous_apply i) continuous_const)
  · refine (show Convex ℝ (cube n) from convex_Icc _ _).inter ?_
    intro x hx y hy b c _ _ _
    change x i = 0 at hx
    change y i = 0 at hy
    change (b • x + c • y) i = 0
    simp [hx, hy]
  · exact inv_mul_cancel₀ hi
  · intro x hx
    change (w i)⁻¹ * x i = 0
    rw [show x i = 0 from hx.2, mul_zero]
  · ext x
    constructor
    · rintro ⟨y, hy, r, hr, rfl⟩
      have hb : y i / w i ∈ Icc (-a) a := by
        apply abs_le.mp
        rw [abs_div]
        exact div_le_div_of_nonneg_right (abs_le.mpr (Zono.mem_cube.mp hy i)) (abs_nonneg _)
      refine ⟨Function.update y i 0, ⟨Zono.mem_cube.mpr ?_, Function.update_self ..⟩,
        y i / w i + r, ⟨by linarith [hb.1, hr.1], by linarith [hb.2, hr.2]⟩, ?_⟩
      · intro j
        by_cases h : j = i
        · simp [h]
        · simpa [h] using Zono.mem_cube.mp hy j
      · ext j
        by_cases h : j = i
        · subst j
          simp [add_mul, div_mul_cancel₀ _ hi]
        · simp [h, hoff j h]
    · rintro ⟨y, ⟨hy, hy0⟩, r, hr, rfl⟩
      change y i = 0 at hy0
      rw [neg_add, ← Set.Icc_add_Icc (by linarith : -a ≤ a) (by linarith : -t ≤ t)] at hr
      obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_add.mp hr
      refine ⟨y + b • w, Zono.mem_cube.mpr ?_, c, hc, by rw [add_smul, add_assoc]⟩
      intro j
      by_cases h : j = i
      · subst j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, zero_add]
        apply abs_le.mp
        rw [abs_mul]
        exact (le_div_iff₀ (abs_pos.mpr hi)).mp (abs_le.mpr hb)
      · simpa [hoff j h] using Zono.mem_cube.mp hy j

/-- Prism criterion in the same form as the first branch of `length_dichotomy`. -/
theorem prism_addSegment_cube {w : Vec n} (hw : w ≠ 0)
    (h : ∀ i j, 0 < dirWeights w i → 0 < dirWeights w j → i = j)
    {t : ℝ} (ht : 0 ≤ t) : Prism (addSegment (cube n) w t) w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  refine prism_cube_coordinate hi (fun j hj => ?_) ht
  by_contra hn
  exact hj (h j i (dirWeights_pos_iff.mpr hn) (dirWeights_pos_iff.mpr hi))

/-- The cube conclusion with its intrinsic infinite-length limit. -/
theorem cube_dichotomy {w : Vec n} (hw : w ≠ 0) :
    (∀ t > 0, Prism (addSegment (cube n) w t) w) ∨
      ∃ t, StationaryMinimum (fun u => iso (addSegment (cube n) w u)) t ∧
        iso (addSegment (cube n) w t) < minorSum (dirWeights w) := by
  rcases (elem_nonneg (dirWeights_nonneg w) 2).eq_or_lt with hz | he
  · left
    intro t ht
    refine prism_addSegment_cube hw ?_ ht.le
    intro i j hi hj
    by_contra hne
    exact ((elem_two_pos_iff (dirWeights_nonneg w)).mpr ⟨i, j, hne, hi, hj⟩).ne hz
  · obtain ⟨t, hm, _, hlt⟩ := exists_length_minimum (dirWeights_nonneg w) (sum_dirWeights hw)
      he (dirMass_pos hw)
    right
    refine ⟨t, hm.congr (fun _ hu => iso_addSegment_cube w hu.le), ?_⟩
    rwa [iso_addSegment_cube w hm.pos.le]

/-- Interface for a value function already reduced to the cube at positive lengths.
An independent length limit identifies the quotient value. -/
theorem cube_dichotomy_of_eq {w : Vec n} (hw : w ≠ 0) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ t > 0, f t = iso (addSegment (cube n) w t)) (hB : Tendsto f atTop (𝓝 B)) :
    (∀ t > 0, Prism (addSegment (cube n) w t) w) ∨
      ∃ t, StationaryMinimum f t ∧ f t < B := by
  rcases cube_dichotomy hw with hp | ⟨t, hm, hlt⟩
  · exact .inl hp
  · have he : B = minorSum (dirWeights w) := endpoint_eq_minorSum (dirMass_pos hw)
      (fun t ht => (hf t ht).trans (iso_addSegment_cube w ht.le)) hB
    exact .inr ⟨t, hm.congr hf, by rw [hf t hm.pos, he]; exact hlt⟩

end Stationary.One

