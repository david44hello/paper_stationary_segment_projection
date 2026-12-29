-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetCone

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

open CubeCLT

variable {d : ℕ} {T : Rows (d+1)}

/-- A point of a prescribed sector, drawn by its radius and the unit face. -/
def point (T : Rows (d+1)) (a : Pins d) : ℝ × Vec d → Vec (d+1) :=
  chart T a ∘ draw d

@[fun_prop] theorem cont_point (T : Rows (d+1)) (a : Pins d) : Continuous (point T a) :=
  (chart T a).continuous_of_finiteDimensional.comp (cont_draw d)

/-- The lift of a sample is exactly the scaled, centered vector with the two pins. -/
theorem lift_point (hT : Frame T) (a : Pins d) (w : ℝ × Vec d) (i : Fin (d+2)) :
    lift T (point T a w) i = radius (d+2) w.1 *
      (pin a (1, w.2) i - (∑ j, w.2 j) / ((d : ℝ)+2)) := by
  have he : point T a w = radius (d+2) w.1 • chart T a (1, w.2) := by
    rw [← map_smul, point, Function.comp_apply, draw, radial]
    simp
  rw [he, lift, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  change _ * lift T (chart T a (1, w.2)) i = _
  rw [lift_chart hT]
  simp [add_assoc, one_add_one_eq_two]

/-- A linear isomorphism maps Lebesgue volume to a constant multiple.
The constant cancels when conditioning on the sector. -/
theorem chart_haar (hT : Frame T) (a : Pins d) :
    ∃ c : ℝ≥0∞, volume.map (chart T a) = c • volume := by
  let L := LinearEquiv.ofBijective (chart T a) (chart_bijective hT a)
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × Vec d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have : Measure.IsAddHaarMeasure (volume.map (chart T a)) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  exact ⟨Measure.addHaarScalarFactor (volume.map (chart T a)) volume,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem point_density (hT : Frame T) (a : Pins d) :
    ∃ c : ℝ≥0∞, (samples d).map (point T a) = c • volume.restrict (sector T a) := by
  obtain ⟨c, hc⟩ := chart_haar hT a
  have hm := (chart T a).continuous_of_finiteDimensional.measurable
  refine ⟨density d * c, ?_⟩
  rw [point, ← Measure.map_map hm (cont_draw d).measurable, map_draw,
    Measure.map_smul _ hm.aemeasurable, ← chart_preimage hT a,
    ← Measure.restrict_map hm (measurable_sector T a), hc, Measure.restrict_smul, smul_smul]

theorem sector_mass (hT : Frame T) (a : Pins d) :
    volume (sector T a) ≠ 0 ∧ volume (sector T a) ≠ ∞ ∧
      (samples d).map (point T a) = uniform (sector T a) := by
  obtain ⟨c, hc⟩ := point_density hT a
  have he := congrArg (fun μ : Measure (Vec (d+1)) => μ univ) hc
  change (samples d).map (point T a) univ = (c • volume.restrict (sector T a)) univ at he
  rw [Measure.map_apply (cont_point _ _).measurable MeasurableSet.univ, preimage_univ,
    measure_univ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at he
  have h₀ : volume (sector T a) ≠ 0 := by
    intro h
    simp [h] at he
  have h₁ : volume (sector T a) ≠ ∞ := by
    intro h
    by_cases h' : c = 0
    · simp [h'] at he
    · rw [h, ENNReal.mul_top h'] at he
      exact ENNReal.one_ne_top he
  have hc' : c = (volume (sector T a))⁻¹ := by
    calc
      c = c * (volume (sector T a) * (volume (sector T a))⁻¹) := by
        rw [ENNReal.mul_inv_cancel h₀ h₁, mul_one]
      _ = _ := by rw [← mul_assoc, ← he, one_mul]
  exact ⟨h₀, h₁, by rw [hc, hc']; rfl⟩

theorem sector_law (hT : Frame T) (a : Pins d) :
    (samples d).map (point T a) = uniform (sector T a) :=
  (sector_mass hT a).2.2

def sampleStats (d : ℕ) (w : ℝ × Vec d) : Triple :=
  boundary (d+2) w.1 (∑ i, w.2 i) (∑ i, (w.2 i)^2)

@[fun_prop] theorem cont_sampleStats (d : ℕ) : Continuous (sampleStats d) := by
  unfold sampleStats boundary radius
  fun_prop

theorem sector_stats (hT : Frame T) (a : Pins d) :
    (uniform (sector T a)).map (triple T) = (samples d).map (sampleStats d) := by
  rw [← sector_law hT a, Measure.map_map (cont_triple T).measurable (cont_point T a).measurable]
  apply Measure.map_congr
  filter_upwards [samples_mem d] with w hw
  exact triple_chart hT a (Ioc_subset_Icc_self (radius_mem d hw.1)) hw.2

theorem restrict_sector_stats (hT : Frame T) (a : Pins d) :
    (volume.restrict (sector T a)).map (triple T) =
      volume (sector T a) • (samples d).map (sampleStats d) := by
  obtain ⟨h₀, h₁, _⟩ := sector_mass hT a
  rw [← sector_stats hT a, uniform, Measure.map_smul _ (cont_triple T).measurable.aemeasurable,
    smul_smul, ENNReal.mul_inv_cancel h₀ h₁, one_smul]

theorem volume_B0_eq (hT : Frame T) :
    volume (B0 T) = ∑ a, volume (sector T a) := by
  rw [cover, measure_iUnion₀ (separate hT) (fun a => (measurable_sector T a).nullMeasurableSet),
    tsum_fintype]

theorem volume_B0_bounds (hT : Frame T) :
    volume (B0 T) ≠ 0 ∧ volume (B0 T) ≠ ∞ := by
  rw [volume_B0_eq hT]
  constructor
  · let a : Pins d := ⟨(0, Fin.succ 0), (Fin.succ_ne_zero (0 : Fin (d+1))).symm⟩
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (sector_mass hT a).1)
      (Finset.single_le_sum (f := fun b => volume (sector T b))
        (fun _ _ => bot_le) (Finset.mem_univ a)))
  · exact (ENNReal.sum_lt_top.mpr (fun a _ => lt_top_iff_ne_top.mpr (sector_mass hT a).2.1)).ne

theorem base_stats (hT : Frame T) :
    (uniform (B0 T)).map (triple T) = (samples d).map (sampleStats d) := by
  obtain ⟨h₀, h₁⟩ := volume_B0_bounds hT
  have hm := (cont_triple T).measurable
  have he : (volume.restrict (B0 T)).map (triple T) =
      volume (B0 T) • (samples d).map (sampleStats d) := by
    ext s hs
    rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul, volume_B0_eq hT, cover,
      Measure.restrict_iUnion_apply_ae (separate hT)
        (fun a => (measurable_sector T a).nullMeasurableSet) (hm hs),
      tsum_fintype, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Measure.map_apply hm hs, restrict_sector_stats hT a, smul_apply, smul_eq_mul]
  rw [uniform, Measure.map_smul _ hm.aemeasurable, he, smul_smul,
    ENNReal.inv_mul_cancel h₀ h₁, one_smul]

end Stationary.Facet
