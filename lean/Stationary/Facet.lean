-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetBoundary

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

open CubeCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The first `d` independent variables with common law `unif` have product law `free d`. -/
theorem iid_free (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) (d : ℕ) :
    HasLaw (fun ω (i : Fin d) => X i ω) (free d) P := by
  have hj := hiX.precomp (g := fun i : Fin d => i.val) Fin.val_injective
  have hm (i : Fin d) := (hu i).aemeasurable
  refine ⟨aemeasurable_pi_iff.mpr hm, ?_⟩
  rw [hj.map_fun_eq_pi_map hm]
  simp only [free, fun i => (hu i).map_eq]

theorem law_eq_samples (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) (d : ℕ) :
    law P X (d+2) = (samples d).map (sampleStats d) := by
  have := hiX.isProbabilityMeasure
  have he : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Y : Ω → Vec d := fun ω i => X i ω
  have hy : HasLaw Y (free d) P := iid_free hiX hu d
  have hm : AEMeasurable (Prod.map id Y) ((expMeasure 1).prod P) := by
    have := hy.aemeasurable
    fun_prop
  have hp : samples d = ((expMeasure 1).prod P).map (Prod.map id Y) := by
    rw [samples, ← hy.map_eq, ← Measure.map_prod_map_of_aemeasurable _ _ aemeasurable_id
      hy.aemeasurable, Measure.map_id]
  have hs : stats X (d+2) = sampleStats d ∘ Prod.map id Y := by
    ext w : 1
    simp only [stats, Nat.add_sub_cancel, Function.comp_apply, Prod.map_fst, Prod.map_snd,
      id_eq, sampleStats, Y]
    rw [Fin.sum_univ_eq_sum_range (fun i => X i w.2),
      Fin.sum_univ_eq_sum_range (fun i => (X i w.2)^2)]
  rw [law, hp, (cont_sampleStats d).measurable.aemeasurable.map_map_of_aemeasurable hm, hs]

variable {h : ℕ} {R : Rows h}

/-- Main distributional identity of Section 4. The frame is arbitrary and
the iid variables can be given on any probability space. -/
theorem uniform_B0_law (hh : 2 ≤ h) (hR : Frame R)
    (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    (uniform (B0 R)).map (triple R) = law P X (h+1) := by
  cases h with
  | zero => omega
  | succ d => exact (base_stats hR).trans (law_eq_samples hiX hu d).symm

theorem uniform_B0_hasLaw (hh : 2 ≤ h) (hR : Frame R)
    (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    HasLaw (triple R) (law P X (h+1)) (uniform (B0 R)) :=
  ⟨(cont_triple R).measurable.aemeasurable, uniform_B0_law hh hR hiX hu⟩

theorem uniform_B0_probability (hh : 2 ≤ h) (hR : Frame R) :
    IsProbabilityMeasure (uniform (B0 R)) := by
  cases h with
  | zero => omega
  | succ d =>
    obtain ⟨h₀, h₁⟩ := volume_B0_bounds hR
    constructor
    rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel h₀ h₁]

theorem avg_eq_integral_uniform {K : Set (Vec h)} (f : Vec h → ℝ) :
    Segments.avg K f = ∫ x, f x ∂uniform K := by
  rw [Segments.avg, uniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    Measure.real_def, div_eq_mul_inv, mul_comm]

/-- Integral identity for every real measurable test, including all continuous tests. -/
theorem avg_B0 (hh : 2 ≤ h) (hR : Frame R) (hiX : iIndepFun X P)
    (hu : ∀ i, HasLaw (X i) unif P) {f : Triple → ℝ} (hf : Measurable f) :
    Segments.avg (B0 R) (fun x => f (triple R x)) = ∫ t, f t ∂law P X (h+1) := by
  rw [avg_eq_integral_uniform]
  exact (uniform_B0_hasLaw hh hR hiX hu).integral_comp hf.aestronglyMeasurable


/-- Array-free version in the dimension convention of the finite CLT. -/
theorem uniform_B0_finiteLaw {d : ℕ} {T : Rows (d+1)} (hT : Frame T) :
    (uniform (B0 T)).map (triple T) = finiteLaw d :=
  base_stats hT

theorem restrict_region (R : Rows h) :
    ((uniform (B0 R)).map (triple R)).restrict region =
      (volume (B0 R))⁻¹ • (volume.restrict (B R)).map (triple R) := by
  have hm := (cont_triple R).measurable
  have hr : MeasurableSet region :=
    (isClosed_le continuous_const (show Continuous CubeCLT.W by unfold CubeCLT.W; fun_prop)).measurableSet
  have he : (triple R ⁻¹' region) ∩ B0 R = B R := by rw [inter_comm]; rfl
  rw [Measure.restrict_map hm hr, uniform, Measure.restrict_smul,
    Measure.restrict_restrict (hm hr), he, Measure.map_smul _ hm.aemeasurable]

theorem mass_region (R : Rows h) :
    ((uniform (B0 R)).map (triple R)) region = (volume (B0 R))⁻¹ * volume (B R) := by
  rw [← Measure.restrict_apply_univ, restrict_region, smul_apply, smul_eq_mul,
    Measure.map_apply (cont_triple R).measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

theorem map_uniform_B (hh : 2 ≤ h) (hR : Frame R) :
    (uniform (B R)).map (triple R) =
      (((uniform (B0 R)).map (triple R)) region)⁻¹ •
        ((uniform (B0 R)).map (triple R)).restrict region := by
  have hb : volume (B0 R) ≠ 0 ∧ volume (B0 R) ≠ ∞ := by
    cases h with
    | zero => omega
    | succ d => exact volume_B0_bounds hR
  rw [mass_region, restrict_region, smul_smul, ENNReal.mul_inv
    (by exact .inl (ENNReal.inv_ne_zero.mpr hb.2)) (by exact .inl (ENNReal.inv_ne_top.mpr hb.1)),
    inv_inv, mul_comm (volume (B0 R)), mul_assoc, ENNReal.mul_inv_cancel hb.1 hb.2, mul_one,
    uniform, Measure.map_smul _ (cont_triple R).measurable.aemeasurable]

theorem avg_B_eq_condAvg (hh : 2 ≤ h) (hR : Frame R) {f : Triple → ℝ} (hf : Measurable f) :
    Segments.avg (B R) (fun x => f (triple R x)) =
      condAvg ((uniform (B0 R)).map (triple R)) f := by
  rw [avg_eq_integral_uniform, ← integral_map (cont_triple R).measurable.aemeasurable
    hf.aestronglyMeasurable, map_uniform_B hh hR, integral_smul_measure, condAvg,
    ENNReal.toReal_inv, smul_eq_mul, Measure.real_def, div_eq_mul_inv, mul_comm]

theorem avg_B (hh : 2 ≤ h) (hR : Frame R) (hiX : iIndepFun X P)
    (hu : ∀ i, HasLaw (X i) unif P) {f : Triple → ℝ} (hf : Measurable f) :
    Segments.avg (B R) (fun x => f (triple R x)) = condAvg (law P X (h+1)) f := by
  rw [avg_B_eq_condAvg hh hR hf, uniform_B0_law hh hR hiX hu]

theorem avg_B_finiteLaw {d : ℕ} {T : Rows (d+1)} (hd : 1 ≤ d) (hT : Frame T)
    {f : Triple → ℝ} (hf : Measurable f) :
    Segments.avg (B T) (fun x => f (triple T x)) = condAvg (finiteLaw d) f := by
  rw [avg_B_eq_condAvg (by omega) hT hf, uniform_B0_finiteLaw hT]


theorem avg_B_continuous (hh : 2 ≤ h) (hR : Frame R) (hiX : iIndepFun X P)
    (hu : ∀ i, HasLaw (X i) unif P) {f : Triple → ℝ} (hf : Continuous f) :
    Segments.avg (B R) (fun x => f (triple R x)) = condAvg (law P X (h+1)) f :=
  avg_B hh hR hiX hu hf.measurable

theorem uniform_B_law (hh : 2 ≤ h) (hR : Frame R)
    (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    (uniform (B R)).map (triple R) =
      ((law P X (h+1)) region)⁻¹ • (law P X (h+1)).restrict region := by
  rw [map_uniform_B hh hR, uniform_B0_law hh hR hiX hu]


section FaceIntegral

variable {d : ℕ} {T : Rows (d+1)}

theorem radiusLaw_mem (d : ℕ) : ∀ᵐ r ∂radiusLaw d, r ∈ Icc (0 : ℝ) 1 := by
  have hm : Measurable (radius (d+2)) := by unfold radius; fun_prop
  change ∀ᵐ r ∂(expMeasure 1).map (radius (d+2)), (0 : ℝ) ≤ r ∧ r ≤ 1
  rw [ae_map_iff hm.aemeasurable measurableSet_Icc]
  exact exp_nonneg_ae.mono fun _ h => Ioc_subset_Icc_self (radius_mem d h)

theorem radius_integral (d : ℕ) (g : ℝ → ℝ) :
    (∫ r, g r ∂radiusLaw d) =
      ∫ r in Icc (0 : ℝ) 1, ((d : ℝ)+1) * r^d * g r := by
  rw [radiusLaw_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pow_nonneg hr.1 _))]

/-- Draw a rate-one exponential and the independent uniforms, then center and scale. -/
theorem avg_sector_exp (hT : Frame T) (a : Pins d) {f : Vec (d+1) → ℝ} (hf : Measurable f) :
    Segments.avg (sector T a) f =
      ∫ w, f (radius (d+2) w.1 • face T a w.2) ∂samples d := by
  rw [avg_eq_integral_uniform, ← sector_law hT a,
    integral_map (cont_point T a).measurable.aemeasurable hf.aestronglyMeasurable]
  simp_rw [point_eq_smul]

/-- The unit face is a compact cube. Consequently no global bound on f is needed. -/
theorem avg_sector_radial (hT : Frame T) (a : Pins d) {f : Vec (d+1) → ℝ}
    (hf : Continuous f) :
    Segments.avg (sector T a) f =
      ∫ r in Icc (0 : ℝ) 1, ((d : ℝ)+1) * r^d *
        ∫ u, f (r • face T a u) ∂free d := by
  let F : ℝ × Vec d → ℝ := fun v => f (v.1 • face T a v.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ cube d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have ha : ∀ᵐ v ∂(radiusLaw d).prod (free d), v ∈ Icc (0 : ℝ) 1 ×ˢ cube d :=
    (Measure.quasiMeasurePreserving_fst.ae (radiusLaw_mem d)).and
      (Measure.quasiMeasurePreserving_snd.ae (free_mem d))
  have hi : Integrable F ((radiusLaw d).prod (free d)) :=
    (MemLp.of_bound (p := 1) hc.aestronglyMeasurable M (ha.mono hM)).integrable le_rfl
  have hm : Measurable (radius (d+2)) := by unfold radius; fun_prop
  have he : (radiusLaw d).prod (free d) =
      (samples d).map (Prod.map (radius (d+2)) id) := by
    rw [samples, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, radiusLaw]
  calc
    _ = ∫ v, F v ∂(radiusLaw d).prod (free d) := by
      rw [avg_sector_exp hT a hf.measurable, he,
        integral_map (hm.prodMap measurable_id).aemeasurable hc.aestronglyMeasurable]
      rfl
    _ = _ := by rw [integral_prod F hi, radius_integral]

/-- For a statistic of the triple a single prescribed face suffices. -/
theorem avg_B0_radial (hT : Frame T) (a : Pins d) {f : Triple → ℝ}
    (hf : Continuous f) :
    Segments.avg (B0 T) (fun x => f (triple T x)) =
      ∫ r in Icc (0 : ℝ) 1, ((d : ℝ)+1) * r^d *
        ∫ u, f (triple T (r • face T a u)) ∂free d := by
  refine Eq.trans ?_ (avg_sector_radial hT a (hf.comp (cont_triple T)))
  have ht := (cont_triple T).measurable
  change Segments.avg _ _ = Segments.avg _ (fun x => f (triple T x))
  rw [avg_eq_integral_uniform, avg_eq_integral_uniform,
    ← integral_map ht.aemeasurable hf.aestronglyMeasurable,
    ← integral_map ht.aemeasurable hf.aestronglyMeasurable, base_stats hT, sector_stats hT]

end FaceIntegral


/-- The gauge-defined domain really is the orthogonal image of the cube. -/
theorem project_cube (hR : Frame R) : R.mulVec '' cube (h+1) = B0 R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, _, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (lift R (R.mulVec y))
    obtain ⟨j, _, lo'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (lift R (R.mulVec y))
    change p R (R.mulVec y) ≤ 1
    rw [p, hi, lo, hi', lo', lift_project hR, lift_project hR]
    have hi₁ : y i ≤ 1 := hy.2 i
    have hj₁ : -1 ≤ y j := hy.1 j
    linarith
  · intro hx
    change (hi R x - lo R x) / 2 ≤ 1 at hx
    refine ⟨lift R x - (fun _ => (hi R x + lo R x) / 2), ?_, ?_⟩
    · constructor
      · intro i
        change -1 ≤ lift R x i - (hi R x + lo R x) / 2
        linarith [lo_le_lift R x i]
      · intro i
        change lift R x i - (hi R x + lo R x) / 2 ≤ 1
        linarith [lift_le_hi R x i]
    · rw [Matrix.mulVec_sub, project_lift hR, project_const hR, sub_zero]

theorem B_volume_pos (R : Rows h) : 0 < volume (B R) := by
  have hp : p R 0 = 0 := by
    have hz : lift R 0 = fun _ => 0 := Matrix.mulVec_zero _
    rw [p, hi, lo, hz, Finset.sup'_const, Finset.inf'_const]
    simp
  have hw : 0 < W R 0 := by
    have hz : Z (0 : Vec h) < 0 := by
      rw [Z, normSq, zero_dotProduct, mul_zero, zero_sub]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    rw [W, C, hp]
    have : (0 : ℝ) < h + 1 := by positivity
    linarith
  have hc : Continuous (W R) :=
    (show Continuous CubeCLT.W from by unfold CubeCLT.W; fun_prop).comp (cont_triple R)
  have ho : IsOpen ({x | p R x < 1} ∩ {x | 0 < W R x}) :=
    (isOpen_lt (cont_p R) continuous_const).inter (isOpen_lt continuous_const hc)
  exact (ho.measure_pos volume ⟨0, hp.trans_lt zero_lt_one, hw⟩).trans_le
    (measure_mono (fun x hx => ⟨le_of_lt (show p R x < 1 from hx.1),
      le_of_lt (show 0 < W R x from hx.2)⟩))

theorem B_volume_finite (hh : 2 ≤ h) (hR : Frame R) : volume (B R) ≠ ∞ := by
  cases h with
  | zero => omega
  | succ d =>
    exact ne_top_of_le_ne_top (volume_B0_bounds hR).2 (measure_mono (fun _ hx => hx.1))

theorem uniform_B_probability (hh : 2 ≤ h) (hR : Frame R) : IsProbabilityMeasure (uniform (B R)) := by
  constructor
  rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (B_volume_pos R).ne' (B_volume_finite hh hR)]

theorem law_region_mass (hh : 2 ≤ h) (hR : Frame R)
    (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    (law P X (h+1)).real region = volume.real (B R) / volume.real (B0 R) := by
  rw [← uniform_B0_law hh hR hiX hu, Measure.real_def, mass_region, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Measure.real_def, Measure.real_def, div_eq_mul_inv, mul_comm]

theorem law_region_mass_pos (hh : 2 ≤ h) (hR : Frame R)
    (hiX : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    0 < (law P X (h+1)).real region := by
  rw [law_region_mass hh hR hiX hu]
  refine div_pos (ENNReal.toReal_pos (B_volume_pos R).ne' (B_volume_finite hh hR)) ?_
  cases h with
  | zero => omega
  | succ d => exact ENNReal.toReal_pos (volume_B0_bounds hR).1 (volume_B0_bounds hR).2

end Stationary.Facet
