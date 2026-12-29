-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CoefficientsDefs
public import Stationary.CubeCLTConditional
public import Stationary.CubeEval
public import Stationary.Facet
public import Segments.ZonotopePrism

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Segments
namespace Stationary.Coefficients
open Facet CubeCLT

/-- Frames exist even in the dimensions below the range of the facet law. -/
theorem exists_frame (h : ℕ) : ∃ T : Rows h, Facet.Frame T := by
  have hn : (fun _ : Fin (h+1) => (1 : ℝ)) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he 0)
  obtain ⟨s, e, _, he, hs⟩ := Zono.unit hn
  obtain ⟨T, hT⟩ := Zono.projection (h := h) he
  exact ⟨T, by rw [hs, Matrix.mulVec_smul, hT.1, smul_zero], hT.2⟩

theorem exists_frames : ∃ R : ∀ h, Rows h, ∀ h, Facet.Frame (R h) :=
  ⟨fun h => (exists_frame h).choose, fun h => (exists_frame h).choose_spec⟩

/-- The cut only depends on the first two coordinates. Multiplying by the
square of the independent standard normal preserves the mean width. -/
theorem condAvg_W_H_sq :
    condAvg limitLaw (fun x => CubeCLT.W x * x.2.2 ^ 2) = CubeEval.pstar := by
  rw [← CubeEval.condAvg_W]
  unfold condAvg CubeCLT.W
  rw [CubeEval.separate_H (fun z => z.1 - 2 * z.2) (fun y => y ^ 2),
    CubeEval.gaussian_sq, mul_one, CubeEval.reduce_pair (fun z => z.1 - 2 * z.2)]

variable {R : ∀ h, Rows h} (hR : ∀ᶠ h in atTop, Facet.Frame (R h))

include hR

/-- Convergence of polynomial-growth tests on the actual perturbed bases. -/
theorem avg_limit {f : Triple → ℝ} (hf : PolyGrowth f) :
    Tendsto (fun h => avg (B (R h)) (fun x => f (triple (R h) x)))
      atTop (𝓝 (condAvg limitLaw f)) := by
  obtain ⟨Ω, m, μ, X, _, hu, hi, hp⟩ := exists_iid ℕ unif
  apply ((condAvg_limit hi hu hf).comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 2, hR] with h hh hT
  exact (Facet.avg_B hh hT hi hu hf.1.measurable).symm

theorem P_limit :
    Tendsto (fun h => Perturb.P (R h)) atTop (𝓝 CubeEval.pstar) := by
  rw [← CubeEval.condAvg_W]
  exact avg_limit hR PolyGrowth.width

theorem cross_limit {f : Triple → ℝ} (hf : PolyGrowth f) :
    Tendsto (fun h => Perturb.cross (R h) (fun x => f (triple (R h) x)))
      atTop (𝓝 (condCov limitLaw CubeCLT.W f)) :=
  (avg_limit hR (PolyGrowth.width.mul hf)).sub
    ((avg_limit hR PolyGrowth.width).mul (avg_limit hR hf))

theorem midSq_limit :
    Tendsto (fun h => avg (B (R h)) (Perturb.midSq (R h))) atTop (𝓝 1) := by
  rw [← CubeEval.condAvg_H_sq]
  apply (avg_limit hR (PolyGrowth.H.pow 2)).congr
  intro h
  rw [show Perturb.midSq (R h) = _ from funext (Perturb.midSq_triple (R h))]

theorem cross_midSq_limit :
    Tendsto (fun h => Perturb.cross (R h) (Perturb.midSq (R h))) atTop (𝓝 0) := by
  have hm := cross_limit hR (PolyGrowth.H.pow 2)
  rw [condCov, condAvg_W_H_sq, CubeEval.condAvg_W, CubeEval.condAvg_H_sq,
    mul_one, sub_self] at hm
  apply hm.congr
  intro h
  rw [show Perturb.midSq (R h) = _ from funext (Perturb.midSq_triple (R h))]

omit hR in
lemma centered_succ (u c y : ℝ) (k : ℕ) :
    (u - c) ^ (k + 1) * y =
      (u - c) ^ k * (u * y) - c * ((u - c) ^ k * y) := by
  rw [pow_succ]
  ring

/-- Centering by the varying finite-dimensional mean is allowed in every
mixed moment. Induct on the power, multiplying the test by one more width. -/
theorem centered_mul_limit (k : ℕ) {f : Triple → ℝ} (hf : PolyGrowth f) :
    Tendsto (fun h => avg (B (R h)) (fun x =>
      (Facet.W (R h) x - Perturb.P (R h)) ^ k * f (triple (R h) x)))
      atTop (𝓝 (condAvg limitLaw (fun x =>
        (CubeCLT.W x - CubeEval.pstar) ^ k * f x))) := by
  induction k generalizing f with
  | zero => simpa only [pow_zero, one_mul] using avg_limit hR hf
  | succ k ih =>
    have hg := (PolyGrowth.width.sub (PolyGrowth.const CubeEval.pstar)).pow k
    have hw := PolyGrowth.width.mul hf
    simp_rw [centered_succ]
    rw [condAvg, integral_sub (hg.mul hw).limit_integrable.integrableOn
      ((hg.mul hf).limit_integrable.const_mul _).integrableOn, integral_const_mul, sub_div,
      mul_div_assoc]
    apply ((ih hw).sub ((P_limit hR).mul (ih hf))).congr'
    filter_upwards [hR] with h hT
    have hc := hf.1
    rw [Perturb.avg_sub_B hT (by fun_prop) (by fun_prop), Chord.Forward.avg_mul]
    rfl

theorem centered_limit (k : ℕ) :
    Tendsto (fun h => avg (B (R h)) (fun x => (Facet.W (R h) x - Perturb.P (R h)) ^ k))
      atTop (𝓝 (condAvg limitLaw (fun x => (CubeCLT.W x - CubeEval.pstar) ^ k))) := by
  simpa only [mul_one] using centered_mul_limit hR k (PolyGrowth.const 1)

omit hR in
theorem dim_atTop : Tendsto (fun h : ℕ => (h : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop

theorem b_limit : Tendsto (fun h => b (R h)) atTop (𝓝 1) := by
  simpa only [b, zero_add] using
    (((centered_limit hR 2).const_mul 3).div_atTop dim_atTop).add (midSq_limit hR)

omit hR in
theorem sqrt_mul_d_eq {h : ℕ} (T : Rows h) :
    Real.sqrt ((h : ℝ) + 1) * d T =
      avg (B T) (fun x => (Facet.W T x - Perturb.P T) ^ 3) / ((h : ℝ) + 1) +
        Perturb.cross T (Perturb.midSq T) := by
  have hn : 0 < (h : ℝ) + 1 := by positivity
  unfold d
  rw [mul_add, pow_succ (Real.sqrt _) 2, Real.sq_sqrt hn.le]
  field_simp

/-- Even on the growing admissible interval the cubic term has a vanishing
coefficient after extracting two powers of t. -/
theorem d_limit :
    Tendsto (fun h : ℕ => Real.sqrt ((h : ℝ) + 1) * d (R h)) atTop (𝓝 0) := by
  simp_rw [sqrt_mul_d_eq]
  simpa only [add_zero] using
    ((centered_limit hR 3).div_atTop dim_atTop).add (cross_midSq_limit hR)

theorem beta_limit :
    Tendsto (fun h => Perturb.beta (R h)) atTop (𝓝 CubeEval.β) := by
  have hs : Tendsto Perturb.zScale atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp dim_atTop)
  have hden : Tendsto (fun h => 1 + Perturb.zScale h * avg (B (R h)) Z) atTop (𝓝 1) := by
    have hz : Tendsto (fun h => avg (B (R h)) Z) atTop
        (𝓝 (condAvg limitLaw (fun x => x.2.1))) := avg_limit hR PolyGrowth.Z
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hs.mul hz)
  have hnum : Tendsto (fun h => -(2 / Real.sqrt 5) * Perturb.cross (R h) Z)
      atTop (𝓝 CubeEval.β) := by
    have hc := (cross_limit hR PolyGrowth.Z).const_mul (-(2 / Real.sqrt 5))
    rw [neg_mul, CubeEval.scaled_condCov_W_G, neg_neg] at hc
    exact hc
  have hp := hnum.div hden one_ne_zero
  rw [div_one] at hp
  exact hp

omit hR in
theorem a_eq {h : ℕ} {T : Rows h} (hT : Facet.Frame T) :
    a T = (h : ℝ) / ((h : ℝ) + 1) * Perturb.beta T := by
  calc
    a T = -(h : ℝ) * ((1 + 1 / Real.sqrt ((h : ℝ) + 1) *
        Perturb.cross T normSq / avg (B T) normSq) - 1) := by unfold a; ring
    _ = _ := by rw [Perturb.horizontal_factor hT]; ring

theorem a_limit : Tendsto (fun h => a (R h)) atTop (𝓝 CubeEval.β) := by
  have ha := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul (beta_limit hR)
  rw [one_mul] at ha
  apply ha.congr'
  filter_upwards [hR] with h hT
  exact (a_eq hT).symm

end Stationary.Coefficients
