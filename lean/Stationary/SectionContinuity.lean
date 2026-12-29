-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.SectionGraph

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof.Sections

variable {h : ℕ} {B : ℝ → Set (Vec h)} {J : Set ℝ}
variable (s : Sections B J) {t : ℝ}
include s

theorem eventually_in (ht : t ∈ J) {x : Vec h} (hx : x ∈ interior (B t)) :
    ∀ᶠ y in 𝓝 t, x ∈ B y := by
  obtain ⟨r,hr,hJ⟩ := s.radius ht
  have hc : ContinuousAt (fun y : ℝ => (1 - |y-t|/r)⁻¹ • x) t := by
    fun_prop (disch := simp)
  have h0 : ∀ᶠ y in 𝓝 t, (1 - |y-t|/r)⁻¹ • x ∈ B t := by
    apply hc.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hx
  filter_upwards [h0,Metric.ball_mem_nhds t hr] with y hy hy'
  rw [Metric.mem_ball,Real.dist_eq] at hy'
  have hp : 0 < 1 - |y-t|/r := sub_pos.mpr ((div_lt_one hr).mpr hy')
  simpa only [smul_inv_smul₀ hp.ne'] using s.inner hr hJ hy' hy

theorem eventually_out (ht : t ∈ J) {x : Vec h} (hx : x ∉ B t) :
    ∀ᶠ y in 𝓝 t, x ∉ B y := by
  obtain ⟨r,hr,hJ⟩ := s.radius ht
  have hc : ContinuousAt (fun y : ℝ => (r/(r+|y-t|)) • x) t := by
    fun_prop (disch := positivity)
  have he : ∀ᶠ y in 𝓝 t, (r/(r+|y-t|)) • x ∈ (B t)ᶜ := by
    apply hc.preimage_mem_nhds
    exact (s.body t ht).compact.isClosed.isOpen_compl.mem_nhds (by simpa [hr.ne'] using hx)
  filter_upwards [he,s.isOpen.mem_nhds ht] with y hy hy' hx'
  exact hy (s.outer hr hJ hy' hx')

theorem integral (ht : t ∈ J) {f : Vec h → ℝ} (hf : Continuous f) :
    ContinuousAt (fun y => ∫ x in B y, f x) t := by
  obtain ⟨r,hr,hJ⟩ := s.radius ht
  let K := Prod.snd '' Amplify.graph B (Icc (t-r) (t+r))
  have hK : IsCompact K := (s.graph_compact hr hJ).image continuous_snd
  have hi : IntegrableOn f K := hf.continuousOn.integrableOn_compact hK
  have hmem : ∀ᶠ y in 𝓝 t, y ∈ Icc (t-r) (t+r) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hlim : Tendsto (fun y => ∫ x, (B y).indicator f x)
      (𝓝 t) (𝓝 (∫ x, (B t).indicator f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖K.indicator f x‖)
      ?_ ?_ (hi.integrable_indicator hK.measurableSet).norm ?_
    · filter_upwards [hmem] with y hy
      exact (hf.measurable.indicator (s.body y (hJ hy)).compact.measurableSet).aestronglyMeasurable
    · filter_upwards [hmem] with y hy
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ B y
      · have hk : x ∈ K := ⟨(y,x),⟨hy,hx⟩,rfl⟩
        rw [indicator_of_mem hx,indicator_of_mem hk]
      · rw [indicator_of_notMem hx,norm_zero]
        exact norm_nonneg _
    · filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ frontier (B t)} = 0 by
        simpa using (s.body t ht).convex.addHaar_frontier volume)] with x hx
      apply tendsto_const_nhds.congr'
      by_cases hxt : x ∈ B t
      · have hin : x ∈ interior (B t) := by
          by_contra hn
          exact hx ⟨subset_closure hxt,hn⟩
        filter_upwards [s.eventually_in ht hin] with y hy
        rw [indicator_of_mem hy,indicator_of_mem hxt]
      · filter_upwards [s.eventually_out ht hxt] with y hy
        rw [indicator_of_notMem hy,indicator_of_notMem hxt]
  rw [integral_indicator (s.body _ ht).compact.measurableSet] at hlim
  apply hlim.congr'
  filter_upwards [hmem] with y hy
  exact integral_indicator (s.body y (hJ hy)).compact.measurableSet

theorem vol (ht : t ∈ J) : ContinuousAt (fun y => volume.real (B y)) t := by
  simpa using (s.integral ht (continuous_const (y := (1:ℝ))))

theorem average (ht : t ∈ J) {f : Vec h → ℝ} (hf : Continuous f) :
    ContinuousAt (fun y => avg (B y) f) t :=
  (s.integral ht hf).div (s.vol ht) (s.body _ ht).vol_pos.ne'

theorem var (ht : t ∈ J) {f : Vec h → ℝ} (hf : Continuous f) :
    ContinuousAt (fun y => variance (B y) f) t :=
  (s.average ht (hf.pow 2)).sub ((s.average ht hf).pow 2)

end DriftProof.Sections

end Stationary
