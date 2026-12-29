-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetChart
public import Stationary.FacetRadius

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

open scoped Pointwise
open CubeCLT

/-- Independent normalized free coordinates. -/
def free (d : ℕ) : Measure (Vec d) := Measure.pi (fun _ => unif)

theorem unif_probability : IsProbabilityMeasure unif where
  measure_univ := by
    rw [unif, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance free_probability (d : ℕ) : IsProbabilityMeasure (free d) := by
  let := unif_probability
  unfold free
  infer_instance

theorem free_eq (d : ℕ) :
    free d = ((2 : ℝ≥0∞)⁻¹)^d • volume.restrict (cube d) := by
  let := unif_probability
  unfold free
  refine Measure.pi_eq fun s hs => ?_
  rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [unif, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem free_mem (d : ℕ) : ∀ᵐ u ∂free d, u ∈ cube d := by
  rw [free_eq]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

def samples (d : ℕ) : Measure (ℝ × Vec d) := (expMeasure 1).prod (free d)

instance samples_probability (d : ℕ) : IsProbabilityMeasure (samples d) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold samples
  infer_instance

theorem samples_mem (d : ℕ) :
    ∀ᵐ w ∂samples d, 0 ≤ w.1 ∧ w.2 ∈ cube d := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold samples
  exact (Measure.quasiMeasurePreserving_fst.ae exp_nonneg_ae).and
    (Measure.quasiMeasurePreserving_snd.ae (free_mem d))

def draw (d : ℕ) (w : ℝ × Vec d) : ℝ × Vec d := radial (radius (d+2) w.1) w.2

@[fun_prop] theorem cont_draw (d : ℕ) : Continuous (draw d) := by
  unfold draw radial radius
  fun_prop

variable {d : ℕ}

theorem cone_slice (s : Set (ℝ × Vec d)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Prod.mk r ⁻¹' (s ∩ cone d) = r • (radial r ⁻¹' s ∩ cube d) := by
  ext z
  constructor
  · rintro ⟨hs, _, hz⟩
    let u : Vec d := fun i => z i / r
    have hu : r • u = z := by
      ext i
      exact mul_div_cancel₀ _ hr.1.ne'
    refine ⟨u, ⟨?_, ?_⟩, hu⟩
    · change (r, r • u) ∈ s
      rwa [hu]
    · exact ⟨fun i => (le_div_iff₀ hr.1).mpr (by simpa using (hz i).1),
        fun i => (div_le_iff₀ hr.1).mpr (by simpa using (hz i).2)⟩
  · rintro ⟨u, ⟨hs, hu⟩, rfl⟩
    exact ⟨hs, radial_mem ⟨hr.1.le, hr.2⟩ hu⟩

/-- Fubini in a truncated cone expressed in the coordinates of its unit face. -/
theorem volume_cone_apply {s : Set (ℝ × Vec d)} (hs : MeasurableSet s) :
    volume.restrict (cone d) s =
      ∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal (r^d) * volume.restrict (cube d) (radial r ⁻¹' s) := by
  rw [Measure.restrict_apply hs, Measure.volume_eq_prod, Measure.prod_apply (hs.inter (measurable_cone d)),
    ← restrict_Ioc_eq_restrict_Icc]
  have hz : ∀ r : ℝ, r ∉ Icc (0 : ℝ) 1 → volume (Prod.mk r ⁻¹' (s ∩ cone d)) = 0 := by
    intro r hr
    have he : Prod.mk r ⁻¹' (s ∩ cone d) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => hr hx.2.1
    rw [he, measure_empty]
  have he : (fun r => volume (Prod.mk r ⁻¹' (s ∩ cone d))) =
      (Icc (0 : ℝ) 1).indicator (fun r => volume (Prod.mk r ⁻¹' (s ∩ cone d))) :=
    by
      funext r
      by_cases hr : r ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hr]
      · rw [indicator_of_notMem hr, hz r hr]
  rw [he, lintegral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with r hr
  have hm : Measurable (radial r : Vec d → ℝ × Vec d) := by unfold radial; fun_prop
  rw [cone_slice s hr, Measure.addHaar_smul_of_nonneg _ hr.1.le,
    Measure.restrict_apply (hm hs)]
  simp [Vec]

def density (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ)+1) * ((2 : ℝ≥0∞)⁻¹)^d

theorem density_pos (d : ℕ) : 0 < density d :=
  pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))))
theorem density_lt_top (d : ℕ) : density d < ∞ := by unfold density; finiteness

/-- The exponential and independent uniforms give constant density in the cone. -/
theorem map_draw (d : ℕ) : (samples d).map (draw d) = density d • volume.restrict (cone d) := by
  ext s hs
  rw [Measure.map_apply (cont_draw d).measurable hs, samples,
    Measure.prod_apply ((cont_draw d).measurable hs), smul_apply, smul_eq_mul,
    volume_cone_apply hs, density, mul_assoc]
  change (∫⁻ e, free d (radial (radius (d+2) e) ⁻¹' s) ∂expMeasure 1) = _
  rw [radius_lintegral d (fun r => free d (radial r ⁻¹' s)),
    ← lintegral_const_mul' (((2 : ℝ≥0∞)⁻¹)^d) _ (by finiteness)]
  congr 1
  apply lintegral_congr
  intro r
  rw [free_eq, smul_apply, smul_eq_mul, mul_left_comm]

end Stationary.Facet
