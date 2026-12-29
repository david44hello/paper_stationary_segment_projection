-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Stationary.OneCubePrism
public import Stationary.Ray
public import Segments.Uniform

@[expose] public section

/-!
# The geometric quotient for a length family reduced to the cube

Apply the ray limit to the original family. Agreement of values at positive
lengths already guarantees regularity there. Only the prism conclusion needs
transport back from the cube coordinates.
-/

noncomputable section
open Set MeasureTheory Filter Topology Segments

namespace Stationary.One

variable {n h : ℕ}

theorem iso_addSegment_cube_pos (w : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    0 < iso (addSegment (cube n) w t) := by
  rw [cube_addSegment_eq w ht, Cube.iso_body, minorSum_cons]
  have hd : 0 < Cube.baseWeight (t • w) := one_div_pos.mpr (Cube.denom_pos _)
  have hw (i : Fin n) : 0 ≤ 1 + 2 * Cube.weights (t • w) i := by
    have := Cube.weights_nonneg (t • w) i
    positivity
  refine add_pos_of_pos_of_nonneg (mul_pos (by positivity) (Finset.prod_pos ?_)) ?_
  · intro i _
    have := Cube.weights_nonneg (t • w) i
    positivity
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ => hw j)

/-- The projected cube has the determinant given by the limiting minor sum. -/
theorem iso_projection_cube {w : Vec (h + 1)} (hw : w ≠ 0)
    {P : Matrix (Fin h) (Fin (h + 1)) ℝ} (hp : Projection w P) :
    iso (P.mulVec '' cube (h + 1)) = minorSum (dirWeights w) :=
  endpoint_eq_minorSum (dirMass_pos hw) (fun _ ht => iso_addSegment_cube w ht.le)
    (Ray.tendsto_iso_addSegment_atTop (cube_body _) hw hp)

theorem regular_of_cube (F : Family h) {w : Vec n}
    (hf : ∀ t > 0, F.value t = iso (addSegment (cube n) w t)) {t : ℝ} (ht : 0 < t) :
    F.regular t := by
  have hpos : 0 < F.value t := (hf t ht).symm ▸ iso_addSegment_cube_pos w ht.le
  have hc : Convex ℝ (F.K t) := by
    rintro _ ⟨v, hv, a, ha, rfl⟩ _ ⟨y, hy, b, hb, rfl⟩ c d hc hd hcd
    refine ⟨c • v + d • y, F.convex hv hy hc hd hcd, c • a + d • b,
      convex_Icc (-t) t ha hb hc hd hcd, ?_⟩
    rw [smul_add, smul_add, add_smul, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul,
      add_add_add_comm]
  refine ⟨ht, ?_⟩
  by_contra he
  have hnull := measure_congr (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume))
  rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at hnull
  simp [Family.value, iso, Measure.real_def, ← hnull] at hpos

/-- Evaluate the original quotient directly with the ray limit. -/
theorem iso_quotient_of_cube (F : Family h) {w : Vec n} (hw : w ≠ 0)
    (hf : ∀ t > 0, F.value t = iso (addSegment (cube n) w t)) :
    iso F.B = minorSum (dirWeights w) := by
  have hr : ∃ b, F.regular b := ⟨1, regular_of_cube F hf zero_lt_one⟩
  exact endpoint_eq_minorSum (dirMass_pos hw)
    (fun t ht => (hf t ht).trans (iso_addSegment_cube w ht.le))
    (Ray.tendsto_value_atTop_of_regular F hr)

/-- The full stationary conclusion in the original coordinates. Only the
prism alternative is stated in the auxiliary cube coordinates. -/
theorem family_dichotomy_of_cube (F : Family h) {w : Vec n} (hw : w ≠ 0)
    (hf : ∀ t > 0, F.value t = iso (addSegment (cube n) w t)) :
    (∀ t > 0, Prism (addSegment (cube n) w t) w) ∨
      ∃ b, F.stationary b ∧ (∀ t, F.stationary t → t = b) ∧ F.value b < iso F.B ∧
        ∀ t, 0 < t → t ≠ b → F.value b < F.value t := by
  have hr : ∃ b, F.regular b := ⟨1, regular_of_cube F hf zero_lt_one⟩
  rcases cube_dichotomy_of_eq hw hf (Ray.tendsto_value_atTop_of_regular F hr) with hp | ⟨b, hm, hb⟩
  · exact .inl hp
  · exact .inr ⟨b, ⟨regular_of_cube F hf hm.pos, hm.hasDerivAt⟩,
      fun _ ht => hm.unique ht.1.1 ht.2.deriv, hb, fun _ ht hne => hm.strictMin ht hne⟩

/-- Proposition 6.1 after a reduction of the original family to the cube. -/
theorem oneExtra_of_cube (F : Family h) {w : Vec n} (hw : w ≠ 0)
    (hf : ∀ t > 0, F.value t = iso (addSegment (cube n) w t))
    (hp : ∀ t > 0, Prism (addSegment (cube n) w t) w → Prism (F.K t) F.w) :
    (∀ t > 0, Prism (F.K t) F.w) ∨
      ∃ b, F.stationary b ∧ (∀ t, F.stationary t → t = b) ∧ F.value b < iso F.B ∧
        ∀ t, 0 < t → t ≠ b → F.value b < F.value t :=
  (family_dichotomy_of_cube F hw hf).imp_left fun h t ht => hp t ht (h t ht)

/-- A stationary value comparison using only agreement with the cube values. -/
theorem no_reversal_of_cube (F : Family h) {w : Vec n} (hw : w ≠ 0)
    (hf : ∀ t > 0, F.value t = iso (addSegment (cube n) w t)) {b : ℝ} (hb : F.stationary b) :
    F.value b ≤ iso F.B ∧
      (F.value b = iso F.B ↔ ∀ i j, w i ≠ 0 → w j ≠ 0 → i = j) := by
  simpa only [dirWeights_pos_iff] using
    no_reversal (dirWeights_nonneg w) (sum_dirWeights hw) (dirMass_pos hw)
      (fun t ht => (hf t ht).trans (iso_addSegment_cube w ht.le))
      (Ray.tendsto_value_atTop_of_regular F ⟨b, hb.1⟩) hb.1.1 hb.2.deriv

end Stationary.One

