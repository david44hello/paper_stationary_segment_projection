-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTFree

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

/-- Three deterministic coefficients. k is the number of free entries. -/
def coeff (k : ℕ) : Triple :=
  (1 / ((k : ℝ) + 1), (Real.sqrt ((k : ℝ) + 2))⁻¹, Real.sqrt k / Real.sqrt ((k : ℝ) + 2))

lemma coeff_tendsto : Tendsto coeff atTop (𝓝 (0, 0, 1)) := by
  have hb : Tendsto (fun k : ℕ => (Real.sqrt ((k : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2) (a := (k:ℝ))) tendsto_natCast_atTop_atTop))
  have hd : Tendsto (fun k : ℕ => Real.sqrt k / Real.sqrt ((k : ℝ) + 2)) atTop (𝓝 1) := by
    simpa [Real.sqrt_div (Nat.cast_nonneg _)] using (tendsto_natCast_div_add_atTop (2 : ℝ)).sqrt
  exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds (hb.prodMk_nhds hd)

/-- Write the potentially singular radial deficit using the continuous divided difference. -/
def deficit (e a : ℝ) := e * (1 + a) * dslope Real.exp 0 (-e * a)

lemma cont_expSlope : Continuous (dslope Real.exp 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne hx).mpr (Real.continuous_exp.continuousAt)

lemma deficit_eq (k : ℕ) (e : ℝ) :
    deficit e (coeff k).1 = ((k : ℝ) + 2) * (1 - radius (k+2) e) := by
  have h := sub_smul_dslope Real.exp 0 (-e * (1 / ((k : ℝ) + 1)))
  simp only [smul_eq_mul, sub_zero, Real.exp_zero] at h
  have he : radius (k+2) e = Real.exp (-e * (1 / ((k : ℝ) + 1))) := by
    unfold radius
    push_cast
    congr 1
    rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]
    ring
  rw [he, show 1 - Real.exp (-e * (1 / ((k : ℝ) + 1))) =
    - (-e * (1 / ((k : ℝ) + 1)) * dslope Real.exp 0 (-e * (1 / ((k : ℝ) + 1)))) by linarith]
  simp only [deficit, coeff]
  field_simp
  ring

/-- Reconstruct the centered and radially scaled statistics from the free CLT pair. -/
def adjust (z : Triple × Triple) : Triple :=
  let e := z.1.1
  let g := z.1.2.1
  let h := z.1.2.2
  let a := z.2.1
  let b := z.2.2.1
  let d := z.2.2.2
  let p := Real.exp (-e * a)
  let c := deficit e a
  (c, p^2 * (d * g) + b / Real.sqrt (4/5) *
      (p^2 * (4 - (d*h)^2) - c * (1+p)), p * (d*h))

@[fun_prop] lemma continuous_adjust : Continuous adjust := by
  have := cont_expSlope
  unfold adjust deficit
  fun_prop

@[simp] lemma adjust_limit (x : Triple) : adjust (x, (0, 0, 1)) = x := by
  simp [adjust, deficit, dslope_same, Real.deriv_exp]

lemma radius_eq (k : ℕ) (e : ℝ) :
    Real.exp (-e * (coeff k).1) = radius (k+2) e := by
  simp only [coeff, radius, Nat.cast_add, Nat.cast_ofNat]
  rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

def raw (X : ℕ → Ω → ℝ) (k : ℕ) := Prod.map (id : ℝ → ℝ) (pairSum X k)

omit [MeasurableSpace Ω] in
lemma scaled_free (X : ℕ → Ω → ℝ) (k : ℕ) (hk : 0 < k) (ω : Ω) :
    (coeff k).2.2 * (pairSum X k ω).1 =
      (3 * (∑ i ∈ Finset.range k, (X i ω)^2) - k) /
        (Real.sqrt ((k : ℝ) + 2) * Real.sqrt (4/5)) ∧
    (coeff k).2.2 * (pairSum X k ω).2 =
      Real.sqrt 3 * (∑ i ∈ Finset.range k, X i ω) / Real.sqrt ((k : ℝ) + 2) := by
  simp only [coeff, pairSum, A, B, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  constructor <;> field_simp

omit [MeasurableSpace Ω] in
lemma adjust_eq_stats (X : ℕ → Ω → ℝ) (k : ℕ) (hk : 0 < k) (ω : ℝ × Ω) :
    adjust (raw X k ω, coeff k) = stats X (k+2) ω := by
  obtain ⟨hg, hh⟩ := scaled_free X k hk ω.2
  simp only [stats, boundary, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    adjust, show raw X k ω = (ω.1, pairSum X k ω.2) from rfl, hg, hh, radius_eq, deficit_eq]
  have h₀ : 0 < (k : ℝ) + 2 := by positivity
  have hs : Real.sqrt (4 * ((k : ℝ) + 2) / 5) =
      Real.sqrt ((k : ℝ) + 2) * Real.sqrt (4/5) := by
    rw [← Real.sqrt_mul h₀.le]
    congr 1
    ring
  rw [hs, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [coeff, div_pow, mul_pow, Real.sq_sqrt h₀.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
    ring
  · dsimp
    ring

lemma rawCLT [IsProbabilityMeasure P] (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    TendstoInDistribution (raw X) atTop id (fun _ => (expMeasure 1).prod P) limitLaw := by
  have hc := freeCLT hi hu
  have hm := hc.forall_aemeasurable
  have hp (k : ℕ) : AEMeasurable (raw X k) ((expMeasure 1).prod P) := by
    unfold raw
    fun_prop
  refine ⟨hp, by fun_prop, ?_⟩
  have he (k : ℕ) : ((expMeasure 1).prod P).map (raw X k) =
      (expMeasure 1).prod (P.map (pairSum X k)) := by
    simpa only [raw, Measure.map_id] using
      (Measure.map_prod_map_of_aemeasurable (expMeasure 1) P aemeasurable_id (hm k)).symm
  have ht := hc.tendsto
  rw! [Measure.map_id] at ht
  have h : Tendsto (fun _ : ℕ => (expMeasure 1).toProbabilityMeasure) atTop
      (𝓝 (expMeasure 1).toProbabilityMeasure) := tendsto_const_nhds
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h.prodMk_nhds ht)
  rw! [Measure.map_id]
  apply hprod.congr
  intro k
  exact Subtype.ext (he k).symm

lemma stats_meas [IsProbabilityMeasure P] (hu : ∀ i, HasLaw (X i) unif P) (n : ℕ) :
    AEMeasurable (stats X n) ((expMeasure 1).prod P) := by
  have h (i : ℕ) : AEMeasurable (fun z : ℝ × Ω => X i z.2) ((expMeasure 1).prod P) :=
    (hu i).aemeasurable.comp_snd
  have hs := Finset.aemeasurable_fun_sum (Finset.range (n-2)) (fun i _ => h i)
  have hq := Finset.aemeasurable_fun_sum (Finset.range (n-2)) (fun i _ => (h i).pow_const 2)
  have hc : Continuous (fun x : Triple => boundary n x.1 x.2.1 x.2.2) := by
    unfold boundary radius
    fun_prop
  exact hc.measurable.comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk (hs.prodMk hq))

/-- The full joint limit, with both pins and all finite-n corrections. -/
theorem jointCLT [IsProbabilityMeasure P] (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    TendstoInDistribution (stats X) atTop id (fun _ => (expMeasure 1).prod P) limitLaw := by
  have ht : TendstoInMeasure ((expMeasure 1).prod P) (fun k _ => coeff k) atTop
      (fun _ => (0, 0, 1)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => by fun_prop) (ae_of_all _ fun _ => coeff_tendsto)
  have h := (rawCLT hi hu).continuous_comp_prodMk_of_tendstoInMeasure_const
    continuous_adjust ht (fun _ => by fun_prop)
  simp only [id_eq, adjust_limit] at h
  refine ⟨stats_meas hu, by fun_prop, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 2]
  apply h.tendsto.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact Subtype.ext (congrArg (fun f => ((expMeasure 1).prod P).map f)
    (funext (adjust_eq_stats X k hk)))

lemma law_prob [IsProbabilityMeasure P] (hu : ∀ i, HasLaw (X i) unif P) (n : ℕ) :
    IsProbabilityMeasure (law P X n) :=
  (Measure.isProbabilityMeasure_map_iff (stats_meas hu n)).2 inferInstance

theorem weak_limit [IsProbabilityMeasure P] (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    Tendsto (β := ProbabilityMeasure Triple) (fun n => (⟨law P X n, law_prob hu n⟩ : ProbabilityMeasure Triple))
      atTop (𝓝 limitLaw.toProbabilityMeasure) := by
  have h := (jointCLT hi hu).tendsto
  rw! [Measure.map_id] at h
  exact h

end Stationary.CubeCLT
