-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.CubeLaw
public import Stationary.Example

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

/-- The upper construction supplies a full-dimensional body after deletion, a strict
reversal and a unique global maximum, in every sufficiently large dimension. -/
theorem strict_threshold_examples : StrictExamples :=
  strict_examples CubeLaw.pStar_bounds CubeLaw.beta_bounds CubeLaw.exp_two_mul_bound

/-- Theorem 1.1. For origin-symmetric nonprisms at positive stationary lengths with
I(K) ≥ I(B), the scaled threshold has the stated asymptotic bounds given the uniform
variance input. The upper bound also holds for strict reversals at unique global maxima. -/
theorem theorem_1_1 (variance : Inputs.QuadraticVariance) : ThresholdLaw :=
  theorem_1_1_of_parts variance (proposition_3_1 variance) strict_threshold_examples

end Stationary
