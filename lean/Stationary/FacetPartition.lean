-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetSector

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

variable {d : ℕ} {T : Rows (d+1)}

/-- A fixed finite order resolves boundary ties. -/
def cell (T : Rows (d+1)) (a : Pins d) : Set (Vec (d+1)) :=
  sector T a \ ⋃ b : Pins d, ⋃ _ : Fintype.equivFin _ b < Fintype.equivFin _ a, sector T b

theorem measurable_cell (T : Rows (d+1)) (a : Pins d) : MeasurableSet (cell T a) :=
  (measurable_sector T a).diff (MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => measurable_sector T b)

theorem disjoint_cells (T : Rows (d+1)) :
    Pairwise fun a b => Disjoint (cell T a) (cell T b) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x ha hb
  rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne hab) with h|h
  · exact hb.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨h, ha.1⟩⟩)
  · exact ha.2 (mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨h, hb.1⟩⟩)

theorem cover_cells (T : Rows (d+1)) : B0 T = ⋃ a, cell T a := by
  classical
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    rw [cover, mem_iUnion] at hx
    obtain ⟨a, ha⟩ := hx
    let s := Finset.univ.filter fun b : Pins d => x ∈ sector T b
    have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    obtain ⟨b, hb, hmin⟩ := s.exists_min_image (Fintype.equivFin _) hs
    refine ⟨b, (Finset.mem_filter.mp hb).2, ?_⟩
    intro h
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    obtain ⟨hlt, hc⟩ := mem_iUnion.mp hc
    exact hlt.not_ge (hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
  · rintro ⟨a, ha⟩
    exact ha.1.1

theorem cell_ae (hT : Frame T) (a : Pins d) : cell T a =ᵐ[volume] sector T a := by
  apply AEDisjoint.sdiff_ae_eq_left
  apply AEDisjoint.iUnion_right_iff.mpr
  intro b
  apply AEDisjoint.iUnion_right_iff.mpr
  intro hb
  exact separate hT (fun e => hb.ne (congrArg (Fintype.equivFin _) e.symm))

theorem cell_law (hT : Frame T) (a : Pins d) :
    (samples d).map (point T a) = uniform (cell T a) := by
  rw [sector_law hT, uniform, uniform, measure_congr (cell_ae hT a),
    Measure.restrict_congr_set (cell_ae hT a)]

/-- A change of pins merely permutes the lifted coordinates. -/
theorem lift_change_pins (hT : Frame T) (a b : Pins d) (v : ℝ × Vec d) (i : Fin (d+2)) :
    lift T (chart T a v) (orderPins a i) = lift T (chart T b v) (orderPins b i) := by
  rw [lift_chart hT, lift_chart hT]
  simp [pin]

theorem hi_change_pins (hT : Frame T) (a b : Pins d) (v : ℝ × Vec d) :
    hi T (chart T a v) ≤ hi T (chart T b v) := by
  apply Finset.sup'_le
  intro i _
  obtain ⟨j, rfl⟩ := (orderPins a).surjective i
  rw [lift_change_pins hT a b]
  exact lift_le_hi _ _ _

theorem lo_change_pins (hT : Frame T) (a b : Pins d) (v : ℝ × Vec d) :
    lo T (chart T a v) ≤ lo T (chart T b v) := by
  apply Finset.le_inf'
  intro i _
  obtain ⟨j, rfl⟩ := (orderPins b).surjective i
  rw [lift_change_pins hT b a]
  exact lo_le_lift _ _ _

theorem base_preimage_eq (hT : Frame T) (a b : Pins d) :
    chart T a ⁻¹' B0 T = chart T b ⁻¹' B0 T := by
  ext v
  simp only [mem_preimage, B0, mem_ofPred_eq, p,
    le_antisymm (hi_change_pins hT a b v) (hi_change_pins hT b a v),
    le_antisymm (lo_change_pins hT a b v) (lo_change_pins hT b a v)]

theorem chart_volume_eq (hT : Frame T) (a b : Pins d) :
    volume.map (chart T a) = volume.map (chart T b) := by
  obtain ⟨c, hc⟩ := chart_haar hT a
  obtain ⟨k, hk⟩ := chart_haar hT b
  have he : volume.map (chart T a) (B0 T) = volume.map (chart T b) (B0 T) := by
    rw [Measure.map_apply (chart T a).continuous_of_finiteDimensional.measurable (measurable_B0 T),
      Measure.map_apply (chart T b).continuous_of_finiteDimensional.measurable (measurable_B0 T),
      base_preimage_eq hT a b]
  obtain ⟨h₀, h₁⟩ := volume_B0_bounds hT
  rw [hc, hk, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    ENNReal.mul_left_inj h₀ h₁] at he
  rw [hc, hk, he]

theorem sector_volume_eq (hT : Frame T) (a b : Pins d) :
    volume (sector T a) = volume (sector T b) := by
  obtain ⟨c, hc⟩ := chart_haar hT a
  have hu (i : Pins d) : (density d * c) * volume (sector T i) = 1 := by
    have hm := (chart T i).continuous_of_finiteDimensional.measurable
    have he : (samples d).map (point T i) univ = 1 := by
      rw [Measure.map_apply (cont_point _ _).measurable MeasurableSet.univ,
        preimage_univ, measure_univ]
    rw [point, ← Measure.map_map hm (cont_draw d).measurable, map_draw,
      Measure.map_smul _ hm.aemeasurable, ← chart_preimage hT i,
      ← Measure.restrict_map hm (measurable_sector T i), chart_volume_eq hT i a,
      hc, Measure.restrict_smul, smul_smul, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ] at he
    exact he
  have he (i : Pins d) : (volume (sector T i))⁻¹ = density d * c := by
    obtain ⟨h₀, h₁, _⟩ := sector_mass hT i
    apply (ENNReal.mul_left_inj h₀ h₁).mp
    rw [hu, ENNReal.inv_mul_cancel h₀ h₁]
  exact inv_injective (he a |>.trans (he b).symm)


theorem card_pins (d : ℕ) : Fintype.card (Pins d) = (d+2) * (d+1) := by
  let e : Fin (d+2) ≃ {p : Fin (d+2) × Fin (d+2) // p.1 = p.2} :=
    { toFun := fun i => ⟨(i,i), rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property) }
  change Fintype.card {p : Fin (d+2) × Fin (d+2) // ¬ p.1 = p.2} = _
  rw [Fintype.card_subtype_compl, ← Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fin, show (d+2)*(d+2) = (d+2)*(d+1) + (d+2) by ring, Nat.add_sub_cancel]

theorem base_volume_per_sector (hT : Frame T) (a : Pins d) :
    volume (B0 T) = (((d : ℝ≥0∞)+2)*(d+1)) * volume (sector T a) := by
  rw [volume_B0_eq hT]
  simp_rw [fun i => sector_volume_eq hT i a]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pins]
  push_cast
  rfl

theorem cell_probability (hT : Frame T) (a : Pins d) :
    uniform (B0 T) (cell T a) = (((d : ℝ≥0∞)+2)*(d+1))⁻¹ := by
  have hs : cell T a ⊆ B0 T := fun _ hx => hx.1.1
  obtain ⟨h₀, h₁, _⟩ := sector_mass hT a
  rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_cell T a),
    inter_eq_left.mpr hs, measure_congr (cell_ae hT a), base_volume_per_sector hT a,
    ENNReal.mul_inv (.inr h₁) (.inr h₀), mul_assoc, ENNReal.inv_mul_cancel h₀ h₁, mul_one]

/-- Exact sampling law for the entire projected cube. The sum ranges over
all ordered pairs of distinct coordinates, each with weight 1 / (n (n-1)). -/
theorem uniform_B0_mixture (hT : Frame T) :
    uniform (B0 T) = (((d : ℝ≥0∞)+2)*(d+1))⁻¹ •
      Measure.sum (fun a : Pins d => (samples d).map (point T a)) := by
  ext s hs
  rw [uniform, smul_apply, smul_eq_mul, cover_cells,
    Measure.restrict_iUnion_apply (disjoint_cells T) (measurable_cell T) hs,
    ← cover_cells, smul_apply, smul_eq_mul, Measure.sum_apply _ hs, tsum_fintype,
    tsum_fintype, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨h₀, h₁, _⟩ := sector_mass hT a
  rw [cell_law hT, uniform, smul_apply, smul_eq_mul, measure_congr (cell_ae hT a),
    base_volume_per_sector hT a, ENNReal.mul_inv (.inr h₁) (.inr h₀), mul_assoc]

end Stationary.Facet
