-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTRestrict

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

/-- Polynomial tests can use any family of polynomial-growth coordinates. -/
lemma PolyGrowth.eval {ι : Type*} {F : ι → Triple → ℝ} (h : ∀ i, PolyGrowth (F i))
    (p : MvPolynomial ι ℝ) :
    PolyGrowth (fun x => MvPolynomial.eval (fun i => F i x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using PolyGrowth.const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)

lemma PolyGrowth.joint (i j k : ℕ) :
    PolyGrowth (fun x => x.1^i * x.2.1^j * x.2.2^k) :=
  ((PolyGrowth.C.pow i).mul (PolyGrowth.Z.pow j)).mul (PolyGrowth.H.pow k)

section Array

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
  [IsProbabilityMeasure P] (hi : iIndepFun X P) (hu : ∀ i, HasLaw (X i) unif P)

include hi hu

theorem integral_limit {f : Triple → ℝ} (hf : PolyGrowth f) :
    Tendsto (fun n => ∫ x, f x ∂law P X n) atTop (𝓝 (∫ x, f x ∂limitLaw)) := by
  simpa using restricted_limit hi hu (w := fun _ => 1) continuous_const (by simp) hf

theorem region_integral_limit {f : Triple → ℝ} (hf : PolyGrowth f) :
    Tendsto (fun n => ∫ x in region, f x ∂law P X n) atTop
      (𝓝 (∫ x in region, f x ∂limitLaw)) :=
  restricted_limit hi hu continuous_W null_boundary hf

theorem region_prob_limit :
    Tendsto (fun n => (law P X n).real region) atTop (𝓝 (limitLaw.real region)) := by
  simpa using region_integral_limit hi hu (PolyGrowth.const 1)

theorem region_eventually_pos :
    ∀ᶠ n in atTop, 0 < (law P X n).real region :=
  (region_prob_limit hi hu).eventually (lt_mem_nhds region_pos)

/-- All continuous tests of polynomial growth converge under the restriction. -/
theorem condAvg_limit {f : Triple → ℝ} (hf : PolyGrowth f) :
    Tendsto (fun n => condAvg (law P X n) f) atTop (𝓝 (condAvg limitLaw f)) :=
  (region_integral_limit hi hu hf).div (region_prob_limit hi hu) region_pos.ne'

theorem condCov_limit {f g : Triple → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    Tendsto (fun n => condCov (law P X n) f g) atTop (𝓝 (condCov limitLaw f g)) :=
  (condAvg_limit hi hu (hf.mul hg)).sub ((condAvg_limit hi hu hf).mul (condAvg_limit hi hu hg))

theorem joint_moment_limit (i j k : ℕ) :
    Tendsto (fun n => condAvg (law P X n) (fun x => x.1^i * x.2.1^j * x.2.2^k))
      atTop (𝓝 (condAvg limitLaw (fun x => x.1^i * x.2.1^j * x.2.2^k))) :=
  condAvg_limit hi hu (PolyGrowth.joint i j k)

theorem P_limit :
    Tendsto (fun n => condAvg (law P X n) W) atTop (𝓝 (condAvg limitLaw W)) :=
  condAvg_limit hi hu PolyGrowth.width

theorem cov_WZ_limit :
    Tendsto (fun n => condCov (law P X n) W (fun x => x.2.1)) atTop
      (𝓝 (condCov limitLaw W (fun x => x.2.1))) :=
  condCov_limit hi hu PolyGrowth.width PolyGrowth.Z

theorem midpoint_limit :
    Tendsto (fun n => condAvg (law P X n) (fun x => x.2.2^2)) atTop
      (𝓝 (condAvg limitLaw (fun x => x.2.2^2))) :=
  condAvg_limit hi hu (PolyGrowth.H.pow 2)

end Array

end Stationary.CubeCLT
