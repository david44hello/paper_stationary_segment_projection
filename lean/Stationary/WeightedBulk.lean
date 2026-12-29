-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedExpansion

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
open Segments.Chord.Forward Segments.Chord.Stats
namespace Stationary.Weight

variable {h : ℕ} {Q B : Set (Vec h)}

variable {A : ℝ → Set (Vec h)} {M T L b t : ℝ} {p G : ℝ → ℝ}

/-- Nested sections minimize the unnormalized integral of every
shifted square. Differentiating with the shift held fixed yields
a quadratic inequality valid for all shifts. -/
theorem moment_two_scalar {S m y : ℝ → ℝ} {p m' y' : ℝ}
    (ht : t ∈ Ioo 0 M) (hs : 0 < S t)
    (hS : HasDerivAt S (-p * S t) t) (hm : HasDerivAt m m' t) (hy : HasDerivAt y y' t)
    (hanti : ∀ a : ℝ, AntitoneOn (fun u => S u * (y u + (m u - a) ^ 2)) (Ico 0 M)) :
    m' ^ 2 ≤ p * (p * y t - y') ∧ y' ≤ p * y t := by
  have hpoly (z : ℝ) : 0 ≤ p * (z * z) + (-2 * m') * z + (p * y t - y') := by
    have hd := hS.fun_mul (hy.fun_add ((hm.sub_const (m t - z)).fun_pow 2))
    have h := (hanti (m t - z)).derivWithin_nonpos (x := t)
    rw [derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2), hd.deriv] at h
    norm_num at h
    apply nonneg_of_mul_nonneg_left _ hs
    linarith only [h]
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  exact ⟨by linarith only [hd], by linarith only [hpoly 0]⟩

theorem Sections.shift_antitone (s : Sections Q A M)
    {f : Vec h → ℝ} (hf : Continuous f) (a : ℝ) :
    AntitoneOn (fun u => survival Q A u * (variance (A u) f + (avg (A u) f - a) ^ 2))
      (Ico 0 M) := by
  intro u hu v hv huv
  have hle := nested_mean (s.body u hu) (s.body v hv) (s.nested hu hv huv)
    (f := fun x => (f x - a) ^ 2) ((hf.sub continuous_const).pow 2) (fun _ _ => sq_nonneg _)
  rw [← s.ratio hu, avg_shift_sq (s.body v hv) hf, avg_shift_sq (s.body u hu) hf,
    div_mul_eq_mul_div, div_le_iff₀' (s.survival_pos hu)] at hle
  exact hle

theorem Sections.ae_moment_two (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (hd : ∀ t ∈ Ioo 0 M, HasDerivWithinAt (fun u => -Real.log (survival Q A u)) (p t) (Ioi t) t)
    {f : Vec h → ℝ} (hf : Continuous f) :
    ∀ᵐ t, t ∈ Ioo 0 M →
      deriv (fun u => avg (A u) f) t ^ 2 ≤
        p t * (p t * variance (A t) f - deriv (fun u => variance (A u) f) t) ∧
      deriv (fun u => variance (A u) f) t ≤ p t * variance (A t) f := by
  filter_upwards [s.ae_survival_deriv hd, s.ae_avg hc hf, s.ae_variance hc hf]
    with t hS hm hy ht
  exact moment_two_scalar (m := fun u => avg (A u) f) (y := fun u => variance (A u) f)
    ht (s.survival_pos (Ioo_subset_Ico_self ht)) (hS ht)
    (hm ht).hasDerivAt (hy ht).hasDerivAt (s.shift_antitone hf)

theorem Sections.correction_measurable (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (hp : MonotoneOn p (Ioo 0 M)) (b : ℝ) :
    AEMeasurable (correction A p b) (volume.restrict (Ioo 0 M)) := by
  have htr := (s.continuousOn_trace hc).mono Ioo_subset_Ico_self
  exact ((aemeasurable_const.mul (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hp)).mul
      (htr.aemeasurable measurableSet_Ioo)).div_const _

/-- Combined cost for an actual interpolating family. `p` is the right
derivative of the negative log survival. -/
theorem section_cost (drift : Drift) (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (s : Sections Q A M) (hi : cov Q = 1)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (hnorm : (∫ t in (0 : ℝ)..M, survival Q A t) = 1)
    (hG : ∀ t, G t = ∫ u in t..M, survival Q A u)
    (hd : ∀ t ∈ Ioo 0 M, HasDerivWithinAt (fun u => -Real.log (survival Q A u)) (p t) (Ioi t) t)
    (hp₀ : ∀ t ∈ Ioo 0 M, 0 ≤ p t) (hp : MonotoneOn p (Ioo 0 M))
    (hx : ∀ t ∈ Ioo 0 M, 0 < 1 - G t / survival Q A t * p t)
    (hT : 0 ≤ T) (hTM : T ≤ M) (hL : 0 ≤ L)
    (hw : ∀ t ∈ Ioo 0 T, Real.exp (-L) ≤ survival Q A t)
    (hb : 0 < b) (hb₂ : b ^ 2 = scaleSq h L) :
    let S := survival Q A
    let m := fun u => avg (A u) (radial b)
    let c := correction A p b
    let v := fun t => Cost.speed (G t / S t) (deriv m t) (c t)
    IntervalIntegrable (fun t => S t * v t) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, S t * v t) ≤ Real.sqrt (2 / 5) := by
  have hsub : Ioo 0 T ⊆ Ioo 0 M := Ioo_subset_Ioo le_rfl hTM
  have hsub' := hsub.trans Ioo_subset_Ico_self
  have h₂ := s.ae_moment_two hc hd (cont_radial b)
  refine Cost.integral_cost_of_moments (Y := fun t => variance (A t) (radial b))
    hT hTM (fun _ ht => s.survival_pos (Ioo_subset_Ico_self ht)) (s.anti.mono hsub') hnorm hG
    (fun t ht => hp₀ t (hsub ht)) (hp.mono hsub) ?_ (fun t ht => hx t (hsub ht)) ?_ ?_
    ((s.correction_measurable hc hp b).mono_measure (Measure.restrict_mono hsub le_rfl))
    ?_ ?_ ?_ ?_
  · filter_upwards [s.ae_survival_deriv hd] with t ht ht' using ht (hsub ht')
  · intro t ht
    exact radial_range drift var hh s.bodyQ hi (s.body t (hsub' ht)) (s.sub (hsub' ht))
      hL (hw t ht) hb₂
  · intro a ha d hd' had
    exact s.ac_variance hc ha.1.le had.le (hsub hd').2 (cont_radial b)
  · filter_upwards with t ht
    let : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
    have ht₀ := hp₀ t (hsub ht)
    have ht₁ := (s.body t (hsub' ht)).cov_posDef.trace_pos
    unfold correction
    positivity
  · filter_upwards [s.ae_expansion hc hd hp, s.ae_cov hc] with t he hd' ht
    obtain ⟨C, hC⟩ := hd' (hsub ht)
    exact moment_one drift var hh s hi (hsub ht) hL (hw t ht) hb hb₂ (he (hsub ht)) hC
  · filter_upwards [h₂] with t ht ht' using (ht (hsub ht')).1
  · filter_upwards [h₂] with t ht ht' using (ht (hsub ht')).2

end Stationary.Weight

