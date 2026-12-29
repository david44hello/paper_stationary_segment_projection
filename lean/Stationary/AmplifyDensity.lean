-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyFubini

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

open Filter Topology Metric

variable {D : ℝ → Set (Vec h)} {I : Set ℝ}

/-- Fibers at nearby points lie inside every open neighborhood of a given fiber. -/
theorem fiber_eventually (hI : IsCompact I) (hg : IsCompact (graph D I))
    (x : Vec (N*h)) {U : Set ℝ} (hu : IsOpen U) (h : fiber D I N x ⊆ U) :
    ∀ᶠ z in 𝓝 x, fiber D I N z ⊆ U := by
  let bad := Prod.snd '' (joint D I N ∩ (Prod.fst ⁻¹' Uᶜ))
  have hc : IsClosed bad := (((compact_joint hI hg N).inter_right
    (hu.isClosed_compl.preimage continuous_fst)).image continuous_snd).isClosed
  have hx : x ∈ badᶜ := by
    rintro ⟨⟨y,z⟩,⟨hp,hy⟩,rfl⟩
    exact hy (h hp)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with z hz y hy
  exact Classical.byContradiction fun hny => hz ⟨(y,z),⟨hy,hny⟩,rfl⟩

/-- Upper semicontinuity follows from compactness of the incidence set. -/
theorem marginal_usc (hI : IsCompact I) (hg : IsCompact (graph D I)) (s : ℝ) (N : ℕ) :
    UpperSemicontinuous (marginal D I s N) := by
  intro x b hb
  let F := fiber D I N x
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let T (n : ℕ) := I ∩ thickening (r n) F
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht (n) : IntegrableOn (tilt s N) (T n) :=
    ((tilt_cont s N).continuousOn.integrableOn_compact hI).mono_set inter_subset_left
  have hm (n) : MeasurableSet (T n) := hI.measurableSet.inter isOpen_thickening.measurableSet
  have ha : Antitone T := by
    intro m n hmn
    have h : r n ≤ r m := by
      unfold r
      gcongr
    exact fun _ hy => ⟨hy.1, thickening_mono h F hy.2⟩
  have he : ⋂ n, T n = F := by
    apply Subset.antisymm
    · intro y hy
      rw [← (show IsClosed F from closed_fiber hI hg x).closure_eq, closure_eq_iInter_thickening]
      refine mem_iInter₂.mpr fun δ hδ => ?_
      obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)).exists
      exact thickening_mono (show r n < δ from hn).le F (mem_iInter.mp hy n).2
    · intro y hy
      exact mem_iInter.mpr fun n => ⟨hy.1,self_subset_thickening (hr n) F hy⟩
  have lim := tendsto_setIntegral_of_antitone hm ha ⟨0,ht 0⟩
  rw [he] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (Iio_mem_nhds hb)).exists
  filter_upwards [fiber_eventually hI hg x isOpen_thickening
    (self_subset_thickening (hr n) F)] with z hz
  apply lt_of_le_of_lt _ hn
  exact setIntegral_mono_set (ht n) (ae_of_all _ fun y => (tilt_pos s N y).le)
    (ae_of_all _ fun _ hy => ⟨hy.1, hz hy⟩)

theorem weight_pos {y : ℝ} (hb : Body (D y)) (s : ℝ) (N : ℕ) : 0 < weight D s N y :=
  mul_pos (tilt_pos _ _ _) (pow_pos (vol_pos hb) _)

theorem integrate_conditionally (hI : IsCompact I) (hg : IsCompact (graph D I))
    (s : ℝ) (N : ℕ) (f : Vec (N*h) → ℝ) (hf : Continuous f) (g : ℝ → ℝ)
    (he : ∀ y ∈ I, (∫ x in repeatSet (D y) N, f x) = volume.real (D y)^N * g y) :
    IntegrableOn (fun y => weight D s N y * g y) I ∧
    (∫ x, f x * marginal D I s N x) = ∫ y in I, weight D s N y * g y := by
  obtain ⟨hi, hv⟩ := disintegrate hI hg s N f hf
  have eq : EqOn (fun y => tilt s N y * ∫ x in repeatSet (D y) N, f x)
      (fun y => weight D s N y * g y) I := by
    intro y hy
    simp only [he y hy, weight, mul_assoc]
  exact ⟨hi.congr_fun eq hI.measurableSet, hv.trans (setIntegral_congr_fun hI.measurableSet eq)⟩

theorem marginal_mass (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (N : ℕ) :
    IntegrableOn (weight D s N) I ∧
    (∫ x, marginal D I s N x) = ∫ y in I, weight D s N y := by
  simpa only [one_mul, mul_one] using integrate_conditionally hI hg s N
    (fun _ => 1) continuous_const (fun _ => 1)
    (fun y hy => by rw [repeat_volume (hb y hy), mul_one])

theorem mass_pos (hI : IsCompact I) (hvol : 0 < volume I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (N : ℕ) : 0 < ∫ x, marginal D I s N x := by
  obtain ⟨hi,he⟩ := marginal_mass hI hg hb s N
  rw [he]
  have hp : 0 ≤ᵐ[volume.restrict I] weight D s N :=
    (ae_restrict_mem hI.measurableSet).mono fun y hy => (weight_pos (hb y hy) s N).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hp hi]
  exact lt_of_lt_of_le hvol (measure_mono fun y hy => ⟨(weight_pos (hb y hy) s N).ne',hy⟩)

end Stationary.Amplify
