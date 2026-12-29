-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyProduct

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

variable {D : ℝ → Set (Vec h)} {I : Set ℝ} {s : ℝ}

/-- Incidence set for all N blocks and the common parameter. -/
def joint (D : ℝ → Set (Vec h)) (I : Set ℝ) (N : ℕ) : Set (ℝ × Vec (N*h)) :=
  {p | p.1 ∈ I ∧ p.2 ∈ repeatSet (D p.1) N}

theorem compact_joint (hI : IsCompact I) (hg : IsCompact (graph D I)) (N : ℕ) :
    IsCompact (joint D I N) := by
  have hj : joint D I N = (Prod.fst ⁻¹' I) ∩
      ⋂ i : Fin N, (fun p : ℝ × Vec (N*h) => (p.1, blocks p.2 i)) ⁻¹' graph D I := by
    ext p
    simp only [joint, repeatSet, graph, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact ⟨fun a => ⟨a.1, fun i => ⟨a.1, a.2 i⟩⟩, fun a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have hc : IsClosed (joint D I N) := by
    rw [hj]
    exact (hI.isClosed.preimage continuous_fst).inter (isClosed_iInter fun i =>
      hg.isClosed.preimage (continuous_fst.prodMk ((continuous_block i).comp continuous_snd)))
  apply (hI.prod (compact_repeat (hg.image continuous_snd) N)).of_isClosed_subset hc
  exact fun p hp => ⟨hp.1, fun i => ⟨(p.1,blocks p.2 i), ⟨hp.1,hp.2 i⟩,rfl⟩⟩

theorem closed_fiber (hI : IsCompact I) (hg : IsCompact (graph D I)) (x : Vec (N*h)) :
    IsClosed (fiber D I N x) :=
  (compact_joint hI hg N).isClosed.preimage (continuous_id.prodMk (continuous_const (y := x)))

theorem marginal_support (hI : IsCompact I) (hg : IsCompact (graph D I)) (s : ℝ) (N : ℕ) :
    HasCompactSupport (marginal D I s N) := by
  apply HasCompactSupport.intro ((compact_joint hI hg N).image continuous_snd)
  intro x hx
  have h0 : fiber D I N x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    hx ⟨(y,x),hy,rfl⟩
  simp [marginal, h0]

theorem marginal_even (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (x : Vec (N*h)) :
    marginal D I s N (-x) = marginal D I s N x := by
  have he : fiber D I N (-x) = fiber D I N x := by
    ext y
    exact ⟨fun hy => ⟨hy.1, fun i => ((hb y hy.1).symm _).mpr (hy.2 i)⟩,
      fun hy => ⟨hy.1, fun i => ((hb y hy.1).symm _).mp (hy.2 i)⟩⟩
  rw [marginal, marginal, he]

theorem tilt_pos (s : ℝ) (N : ℕ) (y : ℝ) : 0 < tilt s N y := Real.exp_pos _

theorem tilt_cont (s : ℝ) (N : ℕ) : Continuous (tilt s N) := by
  unfold tilt
  fun_prop

theorem marginal_nonneg (D : ℝ → Set (Vec h)) (I : Set ℝ) (s : ℝ) (x : Vec (N*h)) :
    0 ≤ marginal D I s N x := integral_nonneg fun y => (tilt_pos s N y).le

/-- Fubini for any continuous statistic. The first conclusion gives integrability
of the section integral without separately assuming measurability of D. -/
theorem disintegrate (hI : IsCompact I) (hg : IsCompact (graph D I))
    (s : ℝ) (N : ℕ) (f : Vec (N*h) → ℝ) (hf : Continuous f) :
    IntegrableOn (fun y => tilt s N y * ∫ x in repeatSet (D y) N, f x) I ∧
    (∫ x, f x * marginal D I s N x) =
      ∫ y in I, tilt s N y * ∫ x in repeatSet (D y) N, f x := by
  let g := (joint D I N).indicator (fun p => tilt s N p.1 * f p.2)
  have hc := compact_joint hI hg N
  have hi : Integrable g ((volume : Measure ℝ).prod volume) :=
    (((tilt_cont s N).comp continuous_fst).mul (hf.comp continuous_snd) |>.continuousOn.integrableOn_compact
      hc).integrable_indicator hc.measurableSet
  have hx (x) : (∫ y, g (y,x)) = f x * marginal D I s N x := by
    have he : (fun y => g (y,x)) = (fiber D I N x).indicator (fun y => tilt s N y * f x) := rfl
    rw [he, integral_indicator (closed_fiber hI hg x).measurableSet, integral_mul_const, mul_comm]
    rfl
  have hy : (fun y => ∫ x, g (y,x)) =
      I.indicator (fun y => tilt s N y * ∫ x in repeatSet (D y) N, f x) := by
    funext y
    by_cases h : y ∈ I
    · have he : (fun x => g (y,x)) =
          (repeatSet (D y) N).indicator (fun x => tilt s N y * f x) := by
        funext x
        by_cases hx : x ∈ repeatSet (D y) N
        · exact (indicator_of_mem (s := joint D I N) (a := (y,x)) ⟨h,hx⟩ _).trans
            (indicator_of_mem hx (fun x => tilt s N y * f x)).symm
        · have hp : (y,x) ∉ joint D I N := fun hp => hx hp.2
          simp only [g, indicator_of_notMem hx, indicator_of_notMem hp]
      have hm : MeasurableSet (repeatSet (D y) N) := by
        have hp : repeatSet (D y) N = (fun x => (y,x)) ⁻¹' joint D I N := by
          ext x; simp [joint,h]
        exact hp.symm ▸ hc.measurableSet.preimage (measurable_const.prodMk measurable_id)
      rw [he, integral_indicator hm, integral_const_mul, indicator_of_mem h]
    · simp [g, indicator, joint, h]
  constructor
  · exact (integrable_indicator_iff hI.measurableSet).mp (hy ▸ hi.integral_prod_left)
  · simp_rw [← hx]
    rw [← integral_prod_symm _ hi, integral_prod _ hi, hy, integral_indicator hI.measurableSet]

end Stationary.Amplify
