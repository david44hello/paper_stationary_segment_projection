-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Raw
public import Stationary.Marginal
public import Stationary.OneBridge
public import Stationary.ProductsBody
public import Stationary.FiveBody
public import Stationary.Endpoint
public import Stationary.Linear

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

/-- Proposition 2.1. Given the quadratic variance bound, take an interpolating family of
origin-symmetric convex bodies of positive dimension on an open interval. At a point
with a second-order log-volume expansion and differentiable covariance, the estimate
holds for every symmetric matrix, including the zero-denominator case. -/
theorem proposition_2_1 (variance : Inputs.QuadraticVariance) : Drift :=
  DriftProof.drift (Raw.rawVariance variance) DriftProof.marginals

/-- Proposition 5.1. Given the quadratic variance bound, both estimates hold for an
isotropic origin-symmetric convex body in dimension n ≥ 2 and every unit direction. -/
theorem proposition_5_1 (variance : Inputs.QuadraticVariance) : EndpointBounds :=
  Endpoint.endpointBounds (proposition_2_1 variance) variance

/-- Stationary consequence of Proposition 5.1 for an origin-symmetric segment family
of dimension n ≥ 2 at a positive stationary length, given both published inputs. -/
theorem stationary_bound (variance : Inputs.QuadraticVariance)
    (projection : Inputs.ProjectionVolume) : LinearBound :=
  linear_of_endpoints (proposition_5_1 variance) projection

/-- Proposition 6.1. For a spanning list of at most n+1 generators in dimension n,
varying a nonzero generator gives prisms at every positive length or a unique
positive stationary length at a strict minimum below the quotient value. -/
theorem proposition_6_1 : OneExtra := One.oneExtra

/-- Theorem 1.2. The ratio at positive stationary lengths for origin-symmetric segment families
in dimension n ≥ 2 has a linear upper bound given the two published estimates. Two
extra generators achieve this order. For n ≥ 3, one extra cannot give strict reversal. -/
theorem theorem_1_2 (variance : Inputs.QuadraticVariance)
    (projection : Inputs.ProjectionVolume) : LossLaw :=
  ⟨stationary_bound variance projection, Products.productExamples,
    FiveBody.fiveExample, noReversal_of_oneExtra proposition_6_1⟩

end Stationary
