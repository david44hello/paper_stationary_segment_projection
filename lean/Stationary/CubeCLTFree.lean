-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTDefs

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

instance probUnif : IsProbabilityMeasure unif where
  measure_univ := by
    rw [unif, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance probExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance probLimit : IsProbabilityMeasure limitLaw := by
  unfold limitLaw
  infer_instance

lemma unif_ae : ∀ᵐ x ∂unif, x ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

lemma unif_pow (k : ℕ) :
    (∫ x, x^k ∂unif) = (1 - (-1 : ℝ)^(k+1)) / (2 * (k+1 : ℝ)) := by
  rw [unif, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num
  field_simp

lemma unif_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f unif := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hf.continuousOn
  exact (MemLp.of_bound (p := 1) hf.aestronglyMeasurable M
    (unif_ae.mono fun x hx => hM x hx)).integrable le_rfl

def A (x : ℝ) : ℝ := (3 * x^2 - 1) / Real.sqrt (4/5)
def B (x : ℝ) : ℝ := Real.sqrt 3 * x

@[fun_prop] lemma contA : Continuous A := by unfold A; fun_prop
@[fun_prop] lemma contB : Continuous B := by unfold B; fun_prop

lemma mean_A : (∫ x, A x ∂unif) = 0 := by
  unfold A
  rw [integral_div, integral_sub (unif_int (by fun_prop)) (unif_int (by fun_prop)),
    integral_const_mul, unif_pow, integral_const]
  norm_num

lemma mean_B : (∫ x, B x ∂unif) = 0 := by
  unfold B
  have h := unif_pow 1
  norm_num at h
  rw [integral_const_mul, h, mul_zero]

lemma mean_AA : (∫ x, A x * A x ∂unif) = 1 := by
  have eq (x : ℝ) : A x * A x = (9 * x^4 - 6 * x^2 + 1) / (4/5) := by
    rw [← sq, A, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp_rw [eq]
  rw [integral_div, integral_add (unif_int (by fun_prop)) (unif_int (by fun_prop)),
    integral_sub (unif_int (by fun_prop)) (unif_int (by fun_prop)), integral_const_mul,
    integral_const_mul, unif_pow, unif_pow, integral_const]
  norm_num

lemma mean_BB : (∫ x, B x * B x ∂unif) = 1 := by
  have eq (x : ℝ) : B x * B x = 3 * x^2 := by
    rw [← sq, B, mul_pow, Real.sq_sqrt (by norm_num)]
  simp_rw [eq]
  rw [integral_const_mul, unif_pow]
  norm_num

lemma mean_AB : (∫ x, A x * B x ∂unif) = 0 := by
  have eq (x : ℝ) : A x * B x = Real.sqrt 3 / Real.sqrt (4/5) * (3 * x^3 - x^1) := by
    unfold A B
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_sub (unif_int (by fun_prop)) (unif_int (by fun_prop)),
    integral_const_mul, unif_pow, unif_pow]
  norm_num

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def step (x : ℝ) : Plane := WithLp.toLp 2 ![A x, B x]

@[fun_prop] lemma cont_step : Continuous step := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (show Continuous (fun x : ℝ => ![A x, B x]) from by
      apply continuous_pi
      intro i
      fin_cases i
      · exact contA
      · exact contB)

lemma mean_step : (∫ x, step x ∂unif) = 0 := by
  have hi : Integrable step unif := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 1) cont_step.continuousOn
    exact (MemLp.of_bound (p := 1) cont_step.aestronglyMeasurable M
      (unif_ae.mono fun x hx => hM x hx)).integrable le_rfl
  ext i
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).integral_comp_comm hi
  apply h.symm.trans
  fin_cases i
  · exact mean_A
  · exact mean_B

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

lemma step_cov {U : Ω → ℝ} (hU : HasLaw U unif P) (i j : Fin 2) :
    cov[fun x => step (U x) i, fun x => step (U x) j; P] = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have hz (k : Fin 2) : (∫ x, step (U x) k ∂P) = 0 := by
    apply (hU.integral_comp (f := fun x => step x k) (by fun_prop)).trans
    fin_cases k
    · exact mean_A
    · exact mean_B
  rw [covariance, hz, hz]
  simp only [sub_zero]
  apply (hU.integral_comp (f := fun x => step x i * step x j) (by fun_prop)).trans
  fin_cases i <;> fin_cases j
  · exact mean_AA
  · exact mean_AB
  · change (∫ x, B x * A x ∂unif) = 0
    simpa only [mul_comm] using mean_AB
  · exact mean_BB

def pairSum (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ × ℝ :=
  ((Real.sqrt k)⁻¹ * ∑ i ∈ Finset.range k, A (X i ω),
   (Real.sqrt k)⁻¹ * ∑ i ∈ Finset.range k, B (X i ω))

def gaussPair := (gaussianReal 0 1).prod (gaussianReal 0 1)
instance probPair : IsProbabilityMeasure gaussPair := by unfold gaussPair; infer_instance

lemma freeCLT [IsProbabilityMeasure P] (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) :
    TendstoInDistribution (pairSum X) atTop id (fun _ => P) gaussPair := by
  let Y : (Fin 2 → ℝ) → Plane := WithLp.toLp 2
  let ν := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  have hY : HasLaw Y (stdGaussian Plane) ν := ⟨by unfold Y; fun_prop, map_pi_eq_stdGaussian⟩
  have hc := tendstoInDistribution_inv_sqrt_smul_sum_stdGaussian
    (X := fun i => step ∘ X i) hY ((hu 0).integral_comp cont_step.aestronglyMeasurable |>.trans
      mean_step) (step_cov (hu 0)) (hi.comp (fun _ => step) (fun _ => cont_step.measurable))
        (fun i => ((hu i).identDistrib (hu 0)).comp cont_step.measurable)
  have hc' := hc.continuous_comp (g := fun x : Plane => (x 0, x 1)) (by fun_prop)
  have eq (k : ℕ) (ω : Ω) :
      ((fun x : Plane => (x 0, x 1)) ((Real.sqrt k)⁻¹ •
        ∑ i ∈ Finset.range k, (step ∘ X i) ω)) = pairSum X k ω := by
    simp [pairSum, step]
  have he : (fun (k : ℕ) ω => ((fun x : Plane => (x 0, x 1)) ((Real.sqrt k)⁻¹ •
        ∑ i ∈ Finset.range k, (step ∘ X i) ω))) = pairSum X := funext fun k => funext (eq k)
  change TendstoInDistribution (fun (k : ℕ) ω => ((fun x : Plane => (x 0, x 1)) ((Real.sqrt k)⁻¹ •
        ∑ i ∈ Finset.range k, (step ∘ X i) ω))) atTop (fun x => ((Y x) 0, (Y x) 1))
        (fun _ => P) ν at hc'
  rw [he] at hc'
  refine ⟨hc'.forall_aemeasurable, by fun_prop, ?_⟩
  have hm : ν.map (fun x => ((Y x) 0, (Y x) 1)) = gaussPair :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
  have ht := hc'.tendsto
  rw! [hm] at ht
  rw! [Measure.map_id]
  exact ht

end Stationary.CubeCLT
