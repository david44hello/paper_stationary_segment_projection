-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTFree

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

/-- We always bound ordinary (finite) integrals of nonnegative functions. -/
structure IntBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (K : ℝ) : Prop where
  int : Integrable f μ
  le : (∫ x, f x ∂μ) ≤ K

namespace IntBound

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {f g : Ω → ℝ} {K L : ℝ}

lemma add (hf : IntBound μ f K) (hg : IntBound μ g L) :
    IntBound μ (fun x => f x + g x) (K + L) := by
  refine ⟨hf.int.add hg.int, ?_⟩
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.le hg.le

lemma const_mul (hf : IntBound μ f K) {r : ℝ} (hr : 0 ≤ r) :
    IntBound μ (fun x => r * f x) (r * K) := by
  refine ⟨hf.int.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le hr

lemma mono (hf : IntBound μ f K) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ f x) : IntBound μ g K := by
  have hi := hf.int.mono' hg h
  exact ⟨hi, (integral_mono_ae hi hf.int (h.mono fun x hx => (le_abs_self _).trans hx)).trans hf.le⟩

lemma fst [SFinite μ] (hf : IntBound μ f K) (ν : Measure Ω') [IsProbabilityMeasure ν] :
    IntBound (μ.prod ν) (fun x => f x.1) K := by
  refine ⟨hf.int.comp_fst ν, ?_⟩
  rw [integral_fun_fst, probReal_univ, one_smul]
  exact hf.le

lemma snd [SFinite μ] (hf : IntBound μ f K) (ν : Measure Ω') [IsProbabilityMeasure ν] :
    IntBound (ν.prod μ) (fun x => f x.2) K := by
  refine ⟨hf.int.comp_snd ν, ?_⟩
  rw [integral_fun_snd, probReal_univ, one_smul]
  exact hf.le

lemma one [IsProbabilityMeasure μ] : IntBound μ (fun _ => 1) 1 :=
  ⟨integrable_const _, by simp⟩

end IntBound

lemma exp_nonneg_ae : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  rw [ae_iff]
  change (volume.withDensity (exponentialPDF 1)) {x | ¬ 0 ≤ x} = 0
  simp only [not_le]
  rw [withDensity_apply' (exponentialPDF 1)]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

lemma exp_abs_pow (d : ℕ) : Integrable (fun x : ℝ => |x|^d) (expMeasure 1) := by
  change Integrable _ (volume.withDensity (exponentialPDF 1))
  rw [integrable_withDensity_iff_integrable_smul'
    (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hi : IntegrableOn (fun x : ℝ => x^(d : ℝ) * Real.exp (-x)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa using integrableOn_rpow_mul_exp_neg_rpow
      (s := (d : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  refine (hi.integrable_indicator measurableSet_Ici).congr (ae_of_all _ fun x => ?_)
  by_cases hx : 0 ≤ x
  · simp [hx, Set.indicator_of_mem, exponentialPDF_of_nonneg hx, abs_of_nonneg hx,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  · simp [hx, exponentialPDF_of_neg (not_le.mp hx)]

lemma gauss_abs_pow (d : ℕ) : Integrable (fun x : ℝ => |x|^d) (gaussianReal 0 1) := by
  by_cases hd : d = 0
  · simp [hd]
  simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) d (by simp)).integrable_norm_pow hd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

lemma subGauss_bound {f : Ω → ℝ} {c : ℝ≥0} (hf : HasSubgaussianMGF f c P) (d : ℕ) :
    IntBound P (fun x => |f x|^d) (d.factorial * (Real.exp (c/2) + Real.exp (c/2))) := by
  have hm (t : ℝ) (ht : t^2 = 1) : IntBound P (fun x => Real.exp (t * f x)) (Real.exp (c/2)) :=
    ⟨hf.integrable_exp_mul t, by simpa [mgf, ht] using hf.mgf_le t⟩
  have h := ((hm 1 (by norm_num)).add (hm (-1) (by norm_num))).const_mul
    (Nat.cast_nonneg (α := ℝ) d.factorial)
  apply h.mono (hf.aemeasurable.abs.pow_const d |>.aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |f x|^d)]
  have h₁ := (div_le_iff₀ (by positivity : 0 < (d.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg (f x)) d)
  rw [mul_comm] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total 0 (f x) with hx | hx
  · rw [abs_of_nonneg hx, one_mul]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, neg_one_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma normalized_subGauss [IsProbabilityMeasure P]
    (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)
    {F : ℝ → ℝ} (hc : Continuous F) (hz : (∫ x, F x ∂unif) = 0) :
    ∃ c : ℝ≥0, ∀ k : ℕ, 0 < k →
      HasSubgaussianMGF (fun x => (Real.sqrt k)⁻¹ * ∑ i ∈ Finset.range k, F (X i x)) c P := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hc.continuousOn
  let c := (‖M - -M‖₊ / 2)^2
  have hF (i : ℕ) : HasSubgaussianMGF (F ∘ X i) c P := by
    apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -M) (b := M)
      (hc.measurable.comp_aemeasurable (hu i).aemeasurable) _
      (((hu i).integral_comp hc.aestronglyMeasurable).trans hz)
    have hu' : ∀ᵐ ω ∂P, X i ω ∈ Icc (-1 : ℝ) 1 :=
      ((hu i).ae_iff (p := fun x => x ∈ Icc (-1 : ℝ) 1) measurableSet_Icc.mem).2 unif_ae
    exact hu'.mono fun ω hω => abs_le.mp (hM _ hω)
  refine ⟨c, fun k hk => ?_⟩
  have h := (HasSubgaussianMGF.sum_of_iIndepFun
    (hi.comp (fun _ => F) (fun _ => hc.measurable))
    (c := fun _ => c) (s := Finset.range k) (fun i _ => hF i)).const_mul (Real.sqrt k)⁻¹
  let r : ℝ≥0 := ⟨(Real.sqrt k)⁻¹ ^ 2, sq_nonneg _⟩
  have he : r * ∑ _i ∈ Finset.range k, c = c := by
    apply NNReal.eq
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change (Real.sqrt k)⁻¹ ^ 2 * (k * (c : ℝ)) = _
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  change HasSubgaussianMGF _ (r * ∑ _i ∈ Finset.range k, c) P at h
  rw [he] at h
  exact h

end Stationary.CubeCLT
