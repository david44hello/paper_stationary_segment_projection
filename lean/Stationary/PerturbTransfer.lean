-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.PerturbRatio
public import Stationary.Ray

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Perturb
open Facet Chord.Geometry
variable {h : ℕ} {R : Rows h}

open Filter Topology
variable {t : ℝ}

/-- The normalized band, with the midpoint and radius of the scaled chords. -/
def scaledBand (R : Rows h) (t : ℝ) :=
  Chord.band (B R) (fun x => t * m R x / Real.sqrt ((h : ℝ)+1)) (density R t)

theorem scaled_K (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    Ray.scaleVertical (Real.sqrt ((h : ℝ)+1) / t) '' (F hR).K (b R t) = scaledBand R t := by
  have hn : 0 < Real.sqrt ((h : ℝ)+1) := by positivity
  let e := Ray.scaleVerticalEquiv (h := h) (div_pos hn ht).ne'
  let k := t / Real.sqrt ((h : ℝ)+1)
  have hk : 0 < k := div_pos ht hn
  have hp (z : Vec (h+1)) : proj h (e z) = proj h z := by
    ext i
    change Ray.scaleVertical (Real.sqrt ((h : ℝ)+1) / t) z i.succ = z i.succ
    simp [Ray.scaleVertical, Ray.scaleVec]
  have hz (z : Vec (h+1)) : e z 0 = k * z 0 := by
    change Ray.scaleVertical (Real.sqrt ((h : ℝ)+1) / t) z 0 = _
    simp [Ray.scaleVertical, Ray.scaleVec, k, inv_div]
  have hw (x : Vec h) : density R t x = k * (W R x + b R t) := by
    rw [← weight_b R ht, weight, b, add_sub_cancel, div_eq_inv_mul, inv_div]
  change e '' (F hR).K (b R t) = scaledBand R t
  rw [K_eq hR ((b_nonneg_iff hR ht).mpr hu)]
  ext z
  obtain ⟨z,rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image, scaledBand, mem_band, mem_band, hp, hz, hw,
    ← div_mul_eq_mul_div, ← mul_sub, ← mul_add, mem_Icc, mem_Icc,
    mul_le_mul_iff_right₀ hk, mul_le_mul_iff_right₀ hk]

theorem body_scaledBand (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) : Body (scaledBand R t) := by
  rw [← scaled_K hR ht hu]
  exact (body_K hR ((b_nonneg_iff hR ht).mpr hu)).linear_image
    (Ray.scaleVerticalEquiv (show Real.sqrt ((h : ℝ)+1) / t ≠ 0 by positivity))

theorem iso_scaledBand (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) : iso (scaledBand R t) = (F hR).value (b R t) := by
  rw [← scaled_K hR ht hu]
  exact Zono.iso_linear
    (Ray.scaleVerticalEquiv (show Real.sqrt ((h : ℝ)+1) / t ≠ 0 by positivity))
    (body_K hR ((b_nonneg_iff hR ht).mpr hu)).compact

theorem scaled_fraction_eq (hR : Facet.Frame R) (ht : 0 < t)
    (hu : t ≤ Real.sqrt ((h : ℝ)+1) / P R) :
    Real.sqrt ((h : ℝ)+1) * (F hR).fraction (b R t) = t * P R := by
  rw [fraction_eq hR ht hu, mul_div_cancel₀ _ (by positivity)]

theorem base_iso_pos (hR : Facet.Frame R) : 0 < iso (F hR).B := by
  rw [F_B, iso]
  exact div_pos (mul_pos (by positivity) (body_B hR).cov_posDef.det_pos)
    (pow_pos (body_B hR).vol_pos _)

/-- An interior strict maximum in t gives stationarity and strict maximality
among all lengths, including length zero. The curve need only agree on the
positive portion of the parameter interval. -/
theorem strong_of_ratio (hR : Facet.Frame R) {J : ℝ → ℝ}
    (he : ∀ u : ℝ, 0 < u → u ≤ Real.sqrt ((h : ℝ)+1) / P R → (F hR).ratio (b R u) = J u)
    (ht : 0 < t) (hu : t < Real.sqrt ((h : ℝ)+1) / P R) (hv : 1 < J t)
    (hm : ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt ((h : ℝ)+1) / P R), u ≠ t → J u < J t) :
    (F hR).strong (b R t) := by
  have hp := base_iso_pos hR
  have hb := (b_pos_iff hR ht).mpr hu
  have hlt : iso (F hR).B < (F hR).value (b R t) := by
    rw [← he t ht hu.le, Family.ratio, lt_div_iff₀ hp, one_mul] at hv
    exact hv
  have hmax (s : ℝ) (hs : 0 ≤ s) (hne : s ≠ b R t) :
      (F hR).value s < (F hR).value (b R t) := by
    have hs' := param_mem hR hs
    have hne' : param R s ≠ t := fun heq =>
      hne ((b_param R s).symm.trans (congrArg (b R) heq))
    have H := hm _ hs' hne'
    rw [← he _ hs'.1 hs'.2, b_param, ← he t ht hu.le, Family.ratio, Family.ratio,
      div_lt_div_iff_of_pos_right hp] at H
    exact H
  have hloc : IsLocalMax (F hR).value (b R t) := by
    filter_upwards [lt_mem_nhds hb] with s hs
    by_cases h : s = b R t
    · exact le_of_eq (congrArg _ h)
    · exact (hmax s hs.le h).le
  have hd : DifferentiableAt ℝ (F hR).value (b R t) :=
    Ray.differentiableAt_iso_addSegment (V := (F hR).V) (body_V hR) (F hR).ne hb
  have hstat : (F hR).stationary (b R t) := by
    refine ⟨regular hR hb, ?_⟩
    simpa only [hloc.deriv_eq_zero] using hd.hasDerivAt
  have hnp : ¬ Prism ((F hR).K (b R t)) (F hR).w :=
    fun hpr => hlt.ne' ((F hR).prism_eq hb.le hpr)
  exact ⟨⟨hstat, hnp, hlt.le⟩, ⟨hstat, hmax⟩, hlt⟩

end Stationary.Perturb
