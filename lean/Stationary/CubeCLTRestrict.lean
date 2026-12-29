-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTMoments

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

@[fun_prop] lemma continuous_W : Continuous W := PolyGrowth.width.1

lemma measurable_region : MeasurableSet region :=
  measurableSet_le measurable_const continuous_W.measurable

theorem null_boundary : ∀ᵐ x ∂limitLaw, W x ≠ 0 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  unfold limitLaw
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun continuous_W.measurable
    measurable_const).compl).2
  refine ae_of_all _ fun e => ?_
  have h : ∀ᵐ x ∂(gaussianReal 0 1).prod (gaussianReal 0 1), x.1 ≠ e/2 :=
    Measure.quasiMeasurePreserving_fst.ae ((gaussianReal 0 1).ae_ne (e/2))
  filter_upwards [h] with x hx
  change e - 2 * x.1 ≠ 0
  exact fun he => hx (by linarith)

theorem region_pos : 0 < limitLaw.real region := by
  have hE : expMeasure 1 (Ici 0) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ici).mp exp_nonneg_ae
  have hG : (gaussianReal 0 1) (Iio 0) ≠ 0 := by
    intro he
    have hv := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)) he
    simp at hv
  have hs : (Ici (0:ℝ)) ×ˢ ((Iio (0:ℝ)) ×ˢ (univ : Set ℝ)) ⊆ region := by
    rintro ⟨e,g,h⟩ ⟨he,hg,_⟩
    change 0 ≤ e at he
    change g < 0 at hg
    change 0 ≤ e - 2*g
    linarith
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [limitLaw, Measure.prod_prod, Measure.prod_prod, hE, measure_univ, one_mul, mul_one]
  exact pos_iff_ne_zero.mpr hG

/-! Bounded continuous approximations on each side of a closed inequality.
    For the upper estimate, a second moment controls the loss from truncation. -/

def cut (w f : Triple → ℝ) (a : ℝ) (k : ℕ) (x : Triple) : ℝ :=
  min (k : ℝ) (f x) * min 1 (max 0 ((k : ℝ) * w x + a))

section Cut

variable {w f : Triple → ℝ}

lemma cut_cont (hw : Continuous w) (hf : Continuous f) (a : ℝ) (k : ℕ) :
    Continuous (cut w f a k) := by unfold cut; fun_prop

lemma cut_range (h0 : ∀ x, 0 ≤ f x) (w : Triple → ℝ) (a : ℝ) (k : ℕ) (x : Triple) :
    0 ≤ cut w f a k x ∧ cut w f a k x ≤ min (k : ℝ) (f x) := by
  have hm : 0 ≤ min (k : ℝ) (f x) := le_min (by positivity) (h0 x)
  exact ⟨mul_nonneg hm (le_min zero_le_one (le_max_left _ _)),
    mul_le_of_le_one_right hm (min_le_left _ _)⟩

lemma cut_int (hw : Continuous w) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (a : ℝ) (k : ℕ)
    (μ : Measure Triple) [IsFiniteMeasure μ] : Integrable (cut w f a k) μ := by
  apply (integrable_const (μ := μ) (k:ℝ)).mono' (cut_cont hw hf a k).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  obtain ⟨hl, hu⟩ := cut_range h0 w a k x
  rw [Real.norm_eq_abs, abs_of_nonneg hl]
  exact hu.trans (min_le_left _ _)

lemma cut_tendsto {x : Triple} (hx : w x ≠ 0) (a : ℝ) :
    Tendsto (fun k => cut w f a k x) atTop
      (𝓝 ({y | 0 ≤ w y}.indicator f x)) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hx with hw | hw
  · filter_upwards [(ht.atTop_mul_const_of_neg hw).eventually (eventually_le_atBot (-a))]
      with k hk
    have he : (k : ℝ) * w x + a ≤ 0 := by linarith
    rw [Set.indicator_of_notMem (show x ∉ {y | 0 ≤ w y} from not_le.mpr hw), cut,
      max_eq_left he, min_eq_right zero_le_one, mul_zero]
  · filter_upwards [(ht.atTop_mul_const hw).eventually (eventually_ge_atTop (1-a)),
      ht.eventually (eventually_ge_atTop (f x))] with k hk hk'
    have he : 1 ≤ (k : ℝ) * w x + a := by linarith
    rw [Set.indicator_of_mem (show x ∈ {y | 0 ≤ w y} from hw.le), cut,
      min_eq_right hk', min_eq_left (he.trans (le_max_right _ _)), mul_one]

lemma cut_integral_limit (hw : Continuous w) (hw0 : ∀ᵐ x ∂limitLaw, w x ≠ 0)
    (hf : PolyGrowth f) (h0 : ∀ x, 0 ≤ f x) (a : ℝ) :
    Tendsto (fun k => ∫ x, cut w f a k x ∂limitLaw) atTop
      (𝓝 (∫ x in {x | 0 ≤ w x}, f x ∂limitLaw)) := by
  rw [← integral_indicator (measurableSet_le measurable_const hw.measurable)]
  apply tendsto_integral_of_dominated_convergence f
    (fun k => (cut_cont hw hf.1 a k).aestronglyMeasurable) hf.limit_integrable
  · refine fun k => ae_of_all _ fun x => ?_
    obtain ⟨hl, hu⟩ := cut_range h0 w a k x
    rw [Real.norm_eq_abs, abs_of_nonneg hl]
    exact hu.trans (min_le_right _ _)
  · exact hw0.mono fun _ hx => cut_tendsto hx a

lemma cut_lower (w : Triple → ℝ) (h0 : ∀ x, 0 ≤ f x) (k : ℕ) (x : Triple) :
    cut w f 0 k x ≤ {y | 0 ≤ w y}.indicator f x := by
  by_cases hx : 0 ≤ w x
  · rw [Set.indicator_of_mem (show x ∈ {y | 0 ≤ w y} from hx)]
    exact (cut_range h0 w 0 k x).2.trans (min_le_right _ _)
  · rw [Set.indicator_of_notMem (show x ∉ {y | 0 ≤ w y} from hx), cut, add_zero,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hx).le),
      min_eq_right zero_le_one, mul_zero]

lemma cut_upper (w f : Triple → ℝ) (h0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk : 0 < k) (x : Triple) :
    {y | 0 ≤ w y}.indicator f x ≤ cut w f 1 k x + (f x)^2 / k := by
  by_cases hx : 0 ≤ w x
  · have he : 1 ≤ (k : ℝ) * w x + 1 := le_add_of_nonneg_left (by positivity)
    rw [Set.indicator_of_mem (show x ∈ {y | 0 ≤ w y} from hx), cut,
      min_eq_left (he.trans (le_max_right _ _)), mul_one]
    rcases le_total (f x) (k : ℝ) with hl | hl
    · rw [min_eq_right hl]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_left hl]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < k) |>.mpr (by nlinarith [h0 x] :
      f x * k ≤ (f x)^2)).trans (le_add_of_nonneg_left (by positivity))
  · rw [Set.indicator_of_notMem (show x ∉ {y | 0 ≤ w y} from hx)]
    exact add_nonneg (cut_range h0 w 1 k x).1 (by positivity)

end Cut

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P]
    {w f : Triple → ℝ}

lemma cut_weak_limit (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)
    (hw : Continuous w) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (a : ℝ) (k : ℕ) :
    Tendsto (fun n => ∫ x, cut w f a k x ∂law P X n) atTop
      (𝓝 (∫ x, cut w f a k x ∂limitLaw)) := by
  have hb (x y : Triple) : dist (cut w f a k x) (cut w f a k y) ≤ (k:ℝ) := by
    obtain ⟨hx, hx'⟩ := cut_range h0 w a k x
    obtain ⟨hy, hy'⟩ := cut_range h0 w a k y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx'.trans (min_le_left _ _), hy'.trans (min_le_left _ _)]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (weak_limit hi hu)
    (BoundedContinuousFunction.mkOfBound ⟨_, cut_cont hw hf a k⟩ k hb)

lemma restricted_nonneg_limit (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)
    (hw : Continuous w) (hw0 : ∀ᵐ x ∂limitLaw, w x ≠ 0)
    (hf : PolyGrowth f) (h0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => ∫ x in {x | 0 ≤ w x}, f x ∂law P X n) atTop
      (𝓝 (∫ x in {x | 0 ≤ w x}, f x ∂limitLaw)) := by
  have hs : MeasurableSet {x | 0 ≤ w x} := measurableSet_le measurable_const hw.measurable
  obtain ⟨_, hI⟩ := law_moments hi hu hf
  obtain ⟨M, hM⟩ := law_moments hi hu (hf.pow 2)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨k, hk⟩ := ((cut_integral_limit hw hw0 hf h0 0).eventually (lt_mem_nhds ha)).exists
    filter_upwards [hI, (cut_weak_limit hi hu hw hf.1 h0 0 k).eventually (lt_mem_nhds hk)]
      with n hn hn'
    have : IsProbabilityMeasure (law P X n) := law_prob hu n
    rw [← integral_indicator hs]
    exact lt_of_lt_of_le hn' (integral_mono (cut_int hw hf.1 h0 0 k _)
      (hn.int.indicator hs) (cut_lower w h0 k))
  · intro b hb
    have ht := (cut_integral_limit hw hw0 hf h0 1).add (tendsto_const_div_atTop_nhds_zero_nat M)
    rw [add_zero] at ht
    obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and
      (ht.eventually (gt_mem_nhds hb))).exists
    have ht' := (cut_weak_limit hi hu hw hf.1 h0 1 k).add_const (M / (k : ℝ))
    filter_upwards [hI, hM, ht'.eventually (gt_mem_nhds hk')] with n hn hnM hn'
    have : IsProbabilityMeasure (law P X n) := law_prob hu n
    have h₁ := cut_int hw hf.1 h0 1 k (law P X n)
    have h₂ := hnM.int.div_const (k:ℝ)
    rw [← integral_indicator hs]
    refine lt_of_le_of_lt ((integral_mono (hn.int.indicator hs) (h₁.add h₂)
      (cut_upper w f h0 hk)).trans ?_) hn'
    simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hnM.le (by positivity))

/-- Polynomial-growth moments restricted by any continuous inequality with null equality set. -/
theorem restricted_limit (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)
    (hw : Continuous w) (hw0 : ∀ᵐ x ∂limitLaw, w x ≠ 0) (hf : PolyGrowth f) :
    Tendsto (fun n => ∫ x in {x | 0 ≤ w x}, f x ∂law P X n) atTop
      (𝓝 (∫ x in {x | 0 ≤ w x}, f x ∂limitLaw)) := by
  have he (μ : Measure Triple) (hp : Integrable (fun x => max (f x) 0) μ)
      (hm : Integrable (fun x => max (-f x) 0) μ) :
      (∫ x in {x | 0 ≤ w x}, max (f x) 0 ∂μ) - (∫ x in {x | 0 ≤ w x}, max (-f x) 0 ∂μ) =
      ∫ x in {x | 0 ≤ w x}, f x ∂μ := by
    rw [← integral_sub hp.integrableOn hm.integrableOn]
    congr 1
    funext x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have ht := (restricted_nonneg_limit hi hu hw hw0 hf.pos (fun _ => le_max_right _ _)).sub
    (restricted_nonneg_limit hi hu hw hw0 hf.neg.pos (fun _ => le_max_right _ _))
  rw [he limitLaw hf.pos.limit_integrable hf.neg.pos.limit_integrable] at ht
  obtain ⟨_, hp⟩ := law_moments hi hu hf.pos
  obtain ⟨_, hm⟩ := law_moments hi hu hf.neg.pos
  exact ht.congr' ((hp.and hm).mono fun n hn => he _ hn.1.int hn.2.int)

end Limits

end Stationary.CubeCLT
