-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.AmplifyDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Zoom

def window (L : ℝ) := Icc (-L) L

def step (N : ℕ) : ℝ := (Real.sqrt N)⁻¹

theorem step_tendsto : Tendsto step atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem step_mul {N : ℕ} (h : 0 < N) : (N:ℝ) * step N ^ 2 = 1 := by
  rw [step, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

theorem step_point (u : ℝ) : Tendsto (fun N => step N * u) atTop (𝓝 0) := by
  simpa using step_tendsto.mul_const u

variable {L : ℝ}

theorem shrink {p : ℝ → Prop} (hp : ∀ᶠ y in 𝓝 0, p y) (L : ℝ) :
    ∀ᶠ N in atTop, ∀ u ∈ window L, p (step N * u) := by
  obtain ⟨ε,hε,hp⟩ := Metric.eventually_nhds_iff.mp hp
  have ht := (step_point L).eventually (gt_mem_nhds hε)
  filter_upwards [ht] with N hN u hu
  apply hp
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ step N by unfold step; positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hu)
    (show 0 ≤ step N by unfold step; positivity)) hN

/-- Uniform control on a fixed window, including measurability for integration. -/
structure Controlled (L : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  cont : ∀ᶠ N in atTop, ContinuousOn (F N) (window L)
  bdd : ∃ R : ℝ, ∀ᶠ N in atTop, ∀ u ∈ window L, |F N u| ≤ R
  lim : ∀ u ∈ window L, Tendsto (fun N => F N u) atTop (𝓝 (f u))

variable {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem Controlled.integrals (h : Controlled L F f) :
    Tendsto (fun N => ∫ u in window L, F N u) atTop (𝓝 (∫ u in window L, f u)) := by
  obtain ⟨R,hR⟩ := h.bdd
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => R)
    (h.cont.mono fun _ hc => hc.aestronglyMeasurable measurableSet_Icc) ?_
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
  · filter_upwards [hR] with N hN
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -L) (b := L))] with u hu
    exact (Real.norm_eq_abs _).trans_le (hN u hu)
  · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -L) (b := L))] with u hu
    exact h.lim u hu

theorem Controlled.mul (h : Controlled L F f) (k : Controlled L G g) :
    Controlled L (fun N u => F N u * G N u) (fun u => f u * g u) := by
  obtain ⟨R,hR⟩ := h.bdd
  obtain ⟨S,hS⟩ := k.bdd
  refine ⟨(h.cont.and k.cont).mono fun N hh => hh.1.mul hh.2, ⟨R*S,?_⟩,
    fun u hu => (h.lim u hu).mul (k.lim u hu)⟩
  filter_upwards [hR,hS] with N hr hs u hu
  rw [abs_mul]
  exact mul_le_mul (hr u hu) (hs u hu) (abs_nonneg _) ((abs_nonneg _).trans (hr u hu))

theorem Controlled.congr (h : Controlled L F f)
    (he : ∀ᶠ N in atTop, ∀ u ∈ window L, G N u = F N u) : Controlled L G f := by
  obtain ⟨R,hR⟩ := h.bdd
  refine ⟨(h.cont.and he).mono fun N hN => hN.1.congr hN.2, ⟨R,?_⟩,
    fun u hu => (h.lim u hu).congr' (he.mono fun _ hN => (hN u hu).symm)⟩
  filter_upwards [hR,he] with N hr hN u hu
  rw [hN u hu]
  exact hr u hu

theorem controlled_of_cont {f : ℝ → ℝ} (hc : ∀ᶠ y in 𝓝 0, ContinuousAt f y) :
    Controlled L (fun N u => f (step N * u)) (fun _ => f 0) := by
  have h₀ := hc.self_of_nhds
  refine ⟨?_,⟨|f 0| + 1,?_⟩, fun u _ => h₀.tendsto.comp (step_point u)⟩
  · filter_upwards [shrink hc L] with N hN u hu
    exact ((hN u hu).comp (f := fun y => step N * y) (by fun_prop)).continuousWithinAt
  · exact shrink (h₀.abs.eventually (ge_mem_nhds (by linarith : |f 0| < |f 0| + 1))) L

theorem continuous_error {p : ℝ} (hd : HasDerivAt f p 0)
    (hc : ∀ᶠ y in 𝓝 0, ContinuousAt f y) :
    ∃ e : ℝ → ℝ, e 0 = p ∧ (∀ᶠ y in 𝓝 0, ContinuousAt e y) ∧
      ∀ y, f y - f 0 = y * e y := by
  let e (y : ℝ) := if y = 0 then p else y⁻¹ * (f y - f 0)
  have h0 : ContinuousAt e 0 := by
    rw [continuousAt_iff_punctured_nhds, show e 0 = p by simp [e]]
    apply hd.tendsto_slope_zero.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [e, show y ≠ 0 from hy]
  refine ⟨e,by simp [e],?_,?_⟩
  · filter_upwards [hc] with y hy
    by_cases h : y = 0
    · exact h.symm ▸ h0
    · apply ContinuousAt.congr
        ((continuousAt_id.inv₀ h).mul (hy.sub (continuousAt_const (y := f 0))))
      filter_upwards [eventually_ne_nhds h] with z hz
      simp [e,hz]
  · intro y
    by_cases h : y = 0
    · simp [h]
    simp [e, h]

def fluct (f : ℝ → ℝ) (N : ℕ) (u : ℝ) := Real.sqrt N * (f (step N * u) - f 0)

theorem controlled_fluct {p : ℝ} (hd : HasDerivAt f p 0)
    (hc : ∀ᶠ y in 𝓝 0, ContinuousAt f y) :
    Controlled L (fluct f) (fun u => u * p) := by
  obtain ⟨e,he,hec,hf⟩ := continuous_error hd hc
  have hid : Controlled L (fun _ u => u) id :=
    ⟨Eventually.of_forall fun _ => continuousOn_id,
      ⟨L,Eventually.of_forall fun _ _ hu => abs_le.mpr hu⟩,fun _ _ => tendsto_const_nhds⟩
  rw [← he]
  apply (hid.mul (controlled_of_cont hec)).congr
  filter_upwards [eventually_gt_atTop 0] with N hN u _
  rw [fluct,hf,step]
  have hpos : 0 < Real.sqrt (N:ℝ) := by positivity
  field_simp

end Zoom

end Stationary
