-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedBulk
public import Stationary.Tail

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments

namespace Stationary

open Tail

/-- The geometric family used by the tail and layer integrals has
the nesting and interpolation properties used by the derivative estimates. -/
theorem Weight.superlevel_sections {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ}
    (hQ : Body Q) (hc : ConcaveOn ℝ Q f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (he : ∀ x ∈ Q, f (-x) = f x) (ha : avg Q f = 1) :
    Weight.Sections Q (superlevelBody Q f) (f 0) where
  pos := one_pos.trans_le (one_le_at_zero hQ hc hn he ha)
  base := superlevelBody_zero hQ hn
  body _ ht := body_superlevelBody hQ hc he ht.2
  nested := fun _ _ _ _ hst => superlevelBody_antitone Q f hst
  interp := interpolates_superlevelBody hQ hc _

/-- Local absolute continuity of the mean and the sharp integral
estimate, in the exact normalization and variables of the tail argument. -/
theorem bulkSpeedBound (drift : Drift) (var : Inputs.QuadraticVariance) : Tail.BulkSpeedBound := by
  intro h hh Q hQ hi f hc hn he ha L hL
  let S := bodySurvival Q f
  let M := f 0
  let b := bParam h L
  have s := Weight.superlevel_sections hQ hc hn he ha
  have hs : SurvivalProfile S M := survivalProfile_bodySurvival hQ hc hn he s.pos
  have hnorm : (∫ t in (0 : ℝ)..M, S t) = 1 :=
    (integral_bodySurvival_eq_avg hQ hc hn he).trans ha
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hb : 0 < b := bParam_pos hh'.le
  have hb₂ : b ^ 2 = Weight.scaleSq h L := by
    unfold b Weight.scaleSq Weight.radius
    rw [bParam_sq hh'.le]
    unfold cL
    ring
  have hT := hs.cutoff_pos hL
  have hTM := hs.cutoff_le hL.le
  have hw : ∀ t ∈ Ioo 0 (hs.cutoff L), Real.exp (-L) ≤ S t :=
    fun _ ht => hs.exp_neg_le_of_lt_cutoff hL ht.1.le ht.2
  constructor
  · intro a u ha' hau hu
    exact s.ac_avg hs.log_concave ha'.le hau (hu.trans_le hTM) (Weight.cont_radial b)
  · exact Weight.section_cost drift var hh s hi hs.log_concave hnorm
      (G := residual S M) (fun _ => rfl) (p := hazard S)
      (fun _ ht => (hs.hasDerivWithinAt_hazard (Ioo_subset_Ico_self ht)).1)
      (fun _ ht => hs.hazard_nonneg (Ioo_subset_Ico_self ht))
      (hs.hazard_monotoneOn.mono Ioo_subset_Ico_self)
      (fun _ ht => (hs.one_sub_residual_div_mul_hazard_bounds (Ioo_subset_Ico_self ht)).2.1)
      hT.le hTM hL.le hw hb hb₂

end Stationary

