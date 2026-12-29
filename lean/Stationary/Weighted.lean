-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedFinite

@[expose] public section

namespace Stationary

/-- Proposition 3.1. The error term is uniform in the body and in the
normalized nonnegative even concave weight. -/
theorem weighted (drift : Drift) (var : Inputs.QuadraticVariance) : Weighted :=
  Tail.weighted_of_bulkSpeedBound var (bulkSpeedBound drift var)

end Stationary

