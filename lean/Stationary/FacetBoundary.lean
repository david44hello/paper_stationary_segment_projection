-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetPartition

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

open CubeCLT

variable {d : ℕ} {T : Rows (d+1)}

/-- The point on the unit face with prescribed free coordinates. -/
def face (T : Rows (d+1)) (a : Pins d) (u : Vec d) : Vec (d+1) := chart T a (1,u)

@[fun_prop] theorem cont_face (T : Rows (d+1)) (a : Pins d) : Continuous (face T a) :=
  (chart T a).continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id)

theorem face_mem (hT : Frame T) (a : Pins d) {u : Vec d} (hu : u ∈ cube d) :
    face T a u ∈ sector T a ∧ p T (face T a u) = 1 := by
  have hv : ((1 : ℝ),u) ∈ cone d := by
    simpa [radial] using radial_mem (r := 1) ⟨zero_le_one, le_rfl⟩ hu
  exact ⟨(Set.ext_iff.mp (chart_preimage hT a) (1,u)).mpr hv, p_chart hT a hv⟩

def direction {h : ℕ} (R : Rows h) (x : Vec h) : Vec h := (p R x)⁻¹ • x

@[fun_prop] theorem measurable_direction {h : ℕ} (R : Rows h) :
    Measurable (direction R) := by unfold direction; fun_prop

theorem point_eq_smul (T : Rows (d+1)) (a : Pins d) (w : ℝ × Vec d) :
    point T a w = radius (d+2) w.1 • face T a w.2 := by
  rw [face, ← map_smul, point, Function.comp_apply, draw, radial]
  simp

theorem coords_point (hT : Frame T) (a : Pins d) :
    (fun w => (p T (point T a w), direction T (point T a w))) =ᵐ[samples d]
      Prod.map (radius (d+2)) (face T a) := by
  filter_upwards [samples_mem d] with w hw
  have hr := radius_mem d hw.1
  have hp : p T (point T a w) = radius (d+2) w.1 :=
    p_chart hT a (radial_mem (Ioc_subset_Icc_self hr) hw.2)
  change (_, _) = (radius (d+2) w.1, face T a w.2)
  rw [direction, hp, point_eq_smul, inv_smul_smul₀ hr.1.ne']

def radiusLaw (d : ℕ) : Measure ℝ := (expMeasure 1).map (radius (d+2))

instance radiusLaw_probability (d : ℕ) : IsProbabilityMeasure (radiusLaw d) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (radius (d+2)) (expMeasure 1)
    by unfold radius; fun_prop)).mpr this

theorem radiusLaw_density (d : ℕ) :
    radiusLaw d = (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun r => ENNReal.ofReal (((d : ℝ)+1) * r^d)) := by
  ext s hs
  have hm : Measurable (radius (d+2)) := by unfold radius; fun_prop
  rw [radiusLaw, Measure.map_apply hm hs, ← setLIntegral_one,
    ← lintegral_indicator (hm hs), withDensity_apply _ hs, ← lintegral_indicator hs]
  have he : (radius (d+2) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) =
      fun e => s.indicator (fun _ => (1 : ℝ≥0∞)) (radius (d+2) e) := by
    ext e
    by_cases h : radius (d+2) e ∈ s <;> simp [h, mem_preimage]
  rw [he, radius_lintegral d (s.indicator (fun _ => (1 : ℝ≥0∞))),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro r
  by_cases h : r ∈ s
  · simp [h, ENNReal.ofReal_mul (show 0 ≤ (d : ℝ)+1 by positivity)]
  · simp [h]

/-- The joint law of normalized direction and radius in one sector factors. -/
theorem sector_polar (hT : Frame T) (a : Pins d) :
    (uniform (sector T a)).map (fun x => (p T x, direction T x)) =
      (radiusLaw d).prod ((free d).map (face T a)) := by
  have hm : Measurable (radius (d+2)) := by unfold radius; fun_prop
  rw [← sector_law hT a, Measure.map_map (by fun_prop) (cont_point T a).measurable,
    radiusLaw, Measure.map_prod_map _ _ hm (cont_face T a).measurable]
  exact Measure.map_congr (coords_point hT a)

/-- The mixture of affine unit faces, with uniform ordered pins. -/
def boundaryLaw (T : Rows (d+1)) : Measure (Vec (d+1)) :=
  (((d : ℝ≥0∞)+2)*(d+1))⁻¹ • Measure.sum (fun a : Pins d => (free d).map (face T a))

instance boundaryLaw_probability (T : Rows (d+1)) : IsProbabilityMeasure (boundaryLaw T) where
  measure_univ := by
    rw [boundaryLaw, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    simp only [Measure.map_apply (cont_face T _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, card_pins,
      nsmul_eq_mul, mul_one]
    push_cast
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem boundaryLaw_ae (hT : Frame T) : ∀ᵐ x ∂boundaryLaw T, p T x = 1 := by
  apply Measure.ae_smul_measure
  rw [Measure.ae_sum_iff]
  intro a
  rw [ae_map_iff (cont_face T a).measurable.aemeasurable
    (measurableSet_eq_fun (cont_p T).measurable measurable_const)]
  exact (free_mem d).mono fun _ hu => (face_mem hT a hu).2

/-- Radial disintegration of the actual projected cube. -/
theorem base_polar (hT : Frame T) :
    (uniform (B0 T)).map (fun x => (p T x, direction T x)) =
      (radiusLaw d).prod (boundaryLaw T) := by
  have hm : Measurable (fun x => (p T x, direction T x)) := by fun_prop
  rw [uniform_B0_mixture hT, Measure.map_smul _ hm.aemeasurable, Measure.map_sum hm.aemeasurable,
    boundaryLaw, Measure.prod_smul_right, Measure.prod_sum_right]
  simp_rw [sector_law hT, sector_polar hT]

theorem gauge_law (hT : Frame T) : (uniform (B0 T)).map (p T) = radiusLaw d := by
  have he := congrArg (Measure.map Prod.fst) (base_polar hT)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod,
    measure_univ, one_smul] at he
  exact he

theorem direction_law (hT : Frame T) :
    (uniform (B0 T)).map (direction T) = boundaryLaw T := by
  have he := congrArg (Measure.map Prod.snd) (base_polar hT)
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod,
    measure_univ, one_smul] at he
  exact he

theorem gauge_indep_direction (hT : Frame T) :
    IndepFun (p T) (direction T) (uniform (B0 T)) := by
  have : IsProbabilityMeasure (uniform (B0 T)) := by
    obtain ⟨h₀, h₁⟩ := volume_B0_bounds hT
    constructor
    rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel h₀ h₁]
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    gauge_law hT, direction_law hT, base_polar hT]

end Stationary.Facet
