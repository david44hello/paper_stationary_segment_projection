-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Threshold
public import Stationary.Reversal
public import Stationary.Perturb
public import Stationary.PeakLimit
public import Stationary.Coefficients
public import Stationary.Weighted

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

/-- Proposition 3.1. Given the quadratic variance bound, the estimate holds uniformly
over isotropic origin-symmetric convex bodies and nonnegative even concave weights
of mean one, for every positive error tolerance and all sufficiently large dimensions. -/
theorem proposition_3_1 (variance : Inputs.QuadraticVariance) : Weighted :=
  weighted (proposition_2_1 variance) variance

theorem strict_examples (hp : 2.1942 < CubeEval.pstar ∧ CubeEval.pstar < 2.1943)
    (hβ : 0.80122 < CubeEval.β ∧ CubeEval.β < 0.80124)
    (he : Real.exp (2*0.80124) < 4.966) : StrictExamples := by
  obtain ⟨R,hR⟩ := Coefficients.exists_frames
  have hr := Eventually.of_forall (f := atTop) hR
  have hP := Coefficients.P_limit hr
  have hmax := Peak.exists_peak hβ.1 hβ.2 he (by linarith [hp.1] : 0 < CubeEval.pstar)
    hP (Coefficients.a_limit hr) (Coefficients.b_limit hr) (Coefficients.d_limit hr)
  refine ⟨1.9955 * 2.1943,by norm_num,?_⟩
  filter_upwards [hmax,hP.eventually (gt_mem_nhds hp.2)] with h hpeak hupper
  obtain ⟨t,ht,hlt,hv,hm⟩ := hpeak
  obtain ⟨b,hs,hq⟩ := Perturb.exists_strong (hR h) (by linarith [ht.1] : 0 < t) hlt hv hm
  refine ⟨Perturb.F (hR h),b,Perturb.body_V (hR h),hs,?_⟩
  rw [hq]
  exact mul_le_mul ht.2.le (le_of_lt hupper) (Perturb.P_pos (hR h)).le (by norm_num)

end Stationary
