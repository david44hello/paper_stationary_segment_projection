-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTGrowth

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

namespace PolyGrowth

variable {f g : Triple → ℝ}

lemma const (a : ℝ) : PolyGrowth (fun _ => a) :=
  ⟨continuous_const, |a|, 0, fun _ => by simp⟩

lemma bounds (hf : PolyGrowth f) : ∃ (K : ℝ) (d : ℕ), 0 ≤ K ∧
    ∀ x, |f x| ≤ K * (1 + ‖x‖)^d := by
  obtain ⟨K, d, h⟩ := hf.2
  exact ⟨K, d, by simpa using (abs_nonneg _).trans (h 0), h⟩

lemma mul (hf : PolyGrowth f) (hg : PolyGrowth g) : PolyGrowth (fun x => f x * g x) := by
  obtain ⟨K, d, hK, h⟩ := hf.bounds
  obtain ⟨L, e, hL, j⟩ := hg.bounds
  refine ⟨hf.1.mul hg.1, K * L, d+e, fun x => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h x) (j x) (abs_nonneg _) (by positivity)

lemma pow (hf : PolyGrowth f) (d : ℕ) : PolyGrowth (fun x => f x^d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

lemma add (hf : PolyGrowth f) (hg : PolyGrowth g) : PolyGrowth (fun x => f x + g x) := by
  obtain ⟨K, d, hK, h⟩ := hf.bounds
  obtain ⟨L, e, hL, j⟩ := hg.bounds
  refine ⟨hf.1.add hg.1, K+L, d+e, fun x => ?_⟩
  rw [add_mul]
  apply (abs_add_le _ _).trans
  exact add_le_add ((h x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by omega)) hK)) ((j x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by omega)) hL))

lemma neg (hf : PolyGrowth f) : PolyGrowth (fun x => - f x) := by
  simpa using (const (-1)).mul hf

lemma sub (hf : PolyGrowth f) (hg : PolyGrowth g) : PolyGrowth (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma abs (hf : PolyGrowth f) : PolyGrowth (fun x => |f x|) := by
  obtain ⟨K, d, h⟩ := hf.2
  exact ⟨hf.1.abs, K, d, fun x => by simpa using h x⟩

lemma pos (hf : PolyGrowth f) : PolyGrowth (fun x => max (f x) 0) := by
  obtain ⟨K, d, h⟩ := hf.2
  refine ⟨hf.1.max continuous_const, K, d, fun x => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (h x)

lemma of_coord (hc : Continuous f) (h : ∀ x, |f x| ≤ ‖x‖) : PolyGrowth f := by
  refine ⟨hc, 1, 1, fun x => ?_⟩
  simpa using (h x).trans (le_add_of_nonneg_left zero_le_one)

lemma C : PolyGrowth Prod.fst := of_coord continuous_fst (fun x => (coord_bounds x).1)
lemma Z : PolyGrowth (fun x => x.2.1) :=
  of_coord (by fun_prop) (fun x => (coord_bounds x).2.1)
lemma H : PolyGrowth (fun x => x.2.2) :=
  of_coord (by fun_prop) (fun x => (coord_bounds x).2.2)
lemma width : PolyGrowth W := C.sub ((const 2).mul Z)

lemma limit_integrable (hf : PolyGrowth f) : Integrable f limitLaw := by
  obtain ⟨K, d, hK, h⟩ := hf.bounds
  have hE := (exp_abs_pow d).comp_fst gaussPair
  have hG := ((gauss_abs_pow d).comp_fst (gaussianReal 0 1)).comp_snd (expMeasure 1)
  have hH := ((gauss_abs_pow d).comp_snd (gaussianReal 0 1)).comp_snd (expMeasure 1)
  have hD : Integrable (powerDom d) limitLaw :=
    (((integrable_const (μ := limitLaw) (1:ℝ)).add hE).add hG).add hH
  apply ((hD.const_mul (2^d : ℝ)).const_mul K).mono' hf.1.aestronglyMeasurable
  exact ae_of_all _ fun x => (h x).trans (mul_le_mul_of_nonneg_left (powerDom_le x d) hK)

end PolyGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P]

lemma raw_moments (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P) (d : ℕ) :
    ∃ K : ℝ, ∀ k : ℕ, 0 < k → IntBound ((expMeasure 1).prod P)
      (fun ω => powerDom d (raw X k ω)) K := by
  obtain ⟨c, ha⟩ := normalized_subGauss hi hu contA mean_A
  obtain ⟨b, hb⟩ := normalized_subGauss hi hu contB mean_B
  have hE : IntBound (expMeasure 1) (fun x => |x|^d) (∫ x, |x|^d ∂expMeasure 1) :=
    ⟨exp_abs_pow d, le_rfl⟩
  refine ⟨1 + (∫ x, |x|^d ∂expMeasure 1) +
    d.factorial * (Real.exp (c/2) + Real.exp (c/2)) +
    d.factorial * (Real.exp (b/2) + Real.exp (b/2)), fun k hk => ?_⟩
  exact (((IntBound.one.add (hE.fst P)).add ((subGauss_bound (ha k hk) d).snd
    (expMeasure 1))).add ((subGauss_bound (hb k hk) d).snd (expMeasure 1)))

lemma law_moments (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)
    {f : Triple → ℝ} (hf : PolyGrowth f) :
    ∃ M : ℝ, ∀ᶠ n in atTop, IntBound (law P X n) f M := by
  obtain ⟨K, d, hK, h⟩ := hf.bounds
  obtain ⟨M, hM⟩ := raw_moments hi hu (2*d)
  refine ⟨K * (20^d * (2^(2*d) * M)), ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have hk : 0 < k := by omega
  have hB := (((hM k hk).const_mul (by positivity : 0 ≤ (2:ℝ)^(2*d))).const_mul
    (by positivity : 0 ≤ (20:ℝ)^d)).const_mul hK
  have hm := stats_meas hu (k+2)
  have ha : ∀ᵐ z ∂(expMeasure 1).prod P, 0 ≤ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae exp_nonneg_ae
  have hb : IntBound ((expMeasure 1).prod P) (f ∘ stats X (k+2)) (K * (20^d * (2^(2*d) * M))) := by
    apply hB.mono (hf.1.measurable.comp_aemeasurable hm).aestronglyMeasurable
    filter_upwards [ha] with z hz
    rw [Function.comp_apply, Real.norm_eq_abs, ← adjust_eq_stats X k hk]
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    apply (pow_le_pow_left₀ (by positivity) (adjust_bound (raw X k z) k hz) d).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (powerDom_le _ _) (by positivity)
  unfold law
  refine ⟨(integrable_map_measure hf.1.aestronglyMeasurable hm).2 hb.int, ?_⟩
  rw [integral_map hm hf.1.aestronglyMeasurable]
  exact hb.le

theorem uniform_absolute_moments (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)
    {f : Triple → ℝ} (hf : PolyGrowth f) (d : ℕ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, IntBound (law P X n) (fun x => |f x|^d) M :=
  law_moments hi hu (hf.abs.pow d)

end Stationary.CubeCLT
