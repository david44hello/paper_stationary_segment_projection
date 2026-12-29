-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Realize

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

/-- The upper construction in Theorem 1.1, including the full dimensionality
of the deleted body and strict comparison at a unique length maximum. -/
def StrictExamples : Prop :=
  ∃ c : ℝ, c < 4.38 ∧ ∀ᶠ h : ℕ in atTop, ∃ (F : Family h) (b : ℝ),
    Body F.V ∧ F.strong b ∧ Real.sqrt (h+1) * F.fraction b ≤ c

theorem threshold_nonneg (h : ℕ) (strict : Bool) : 0 ≤ threshold h strict := by
  apply le_csInf (insert_nonempty _ _)
  intro q hq
  rcases mem_insert_iff.mp hq with rfl | ⟨F,b,hb,rfl⟩
  · norm_num
  · exact div_nonneg measureReal_nonneg measureReal_nonneg

theorem scaled_lower (strict : Bool) : IsBoundedUnder (· ≥ ·) atTop (scaled strict) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun h =>
    mul_nonneg (Real.sqrt_nonneg _) (threshold_nonneg h strict))⟩

theorem scaled_mono (h : ℕ) : scaled false h ≤ scaled true h := by
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply le_csInf (insert_nonempty _ _)
  intro q hq
  apply csInf_le (show BddBelow (insert 1 {x : ℝ | ∃ (F : Family h) (b : ℝ),
      F.feasible b ∧ x = F.fraction b}) from ?_)
  · rcases mem_insert_iff.mp hq with rfl | ⟨F,b,hb,rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨F,b,hb.2.1,rfl⟩
  · refine ⟨0, ?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨F,b,_,rfl⟩
    · norm_num
    · exact div_nonneg measureReal_nonneg measureReal_nonneg

theorem scaled_upper {h : ℕ} {F : Family h} {b : ℝ}
    (hv : Body F.V) (hs : F.strong b) :
    scaled true h ≤ Real.sqrt (h+1) * F.fraction b := by
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold threshold
  refine csInf_le ?_ (mem_insert_of_mem _ ⟨F,b,⟨hv,hs⟩,rfl⟩)
  refine ⟨0, ?_⟩
  intro x hx
  rcases mem_insert_iff.mp hx with rfl | ⟨G,t,_,rfl⟩
  · norm_num
  · exact div_nonneg measureReal_nonneg measureReal_nonneg

theorem strict_examples_of_limit {r : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto r atTop (𝓝 a)) (ha : a < 4.38)
    (he : ∀ᶠ h : ℕ in atTop, ∃ (F : Family h) (b : ℝ),
      Body F.V ∧ F.strong b ∧ Real.sqrt (h+1) * F.fraction b = r h) :
    StrictExamples := by
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  refine ⟨c,hc',?_⟩
  filter_upwards [he, ht.eventually (gt_mem_nhds hc)] with h hh hh'
  obtain ⟨F,b,hv,hs,hq⟩ := hh
  exact ⟨F,b,hv,hs,hq.trans_le (le_of_lt hh')⟩

/-- Theorem 1.1 reduced to the weighted moment bound and the strict examples. -/
theorem theorem_1_1_of_parts (var : Inputs.QuadraticVariance) (weighted : Weighted)
    (upper : StrictExamples) : ThresholdLaw := by
  obtain ⟨c,hc,hu⟩ := upper
  have hbound : ∀ᶠ h in atTop, scaled true h ≤ c := by
    filter_upwards [hu] with h hh
    obtain ⟨F,b,hv,hs,hle⟩ := hh
    exact (scaled_upper hv hs).trans hle
  have hu₁ : IsBoundedUnder (· ≤ ·) atTop (scaled true) := ⟨c, eventually_map.mpr hbound⟩
  have hu₂ : IsBoundedUnder (· ≤ ·) atTop (scaled false) :=
    ⟨c, eventually_map.mpr (hbound.mono fun h h' => (scaled_mono h).trans h')⟩
  have hr : Root Lower.s0 := ⟨⟨Lower.s0_pos,Lower.s0_lt_one⟩, Lower.s0_eq⟩
  exact ⟨Lower.s0, hr, fun s hs => Lower.existsUnique_root.unique hs hr,
    Lower.decimal_bound, lower_threshold var weighted hu₂.isCoboundedUnder_ge,
    liminf_le_limsup hu₂ (scaled_lower false),
    limsup_le_limsup (Eventually.of_forall scaled_mono)
      (scaled_lower false).isCoboundedUnder_le hu₁,
    (limsup_le_of_le (scaled_lower true).isCoboundedUnder_le hbound).trans_lt hc⟩

end Stationary
