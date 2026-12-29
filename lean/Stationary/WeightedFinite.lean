-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedBridge

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments

namespace Stationary

/-- The quantitative estimate before choosing a fixed cutoff and taking
the dimension large. -/
theorem weighted_finite (drift : Drift) (var : Inputs.QuadraticVariance)
    {h : ℕ} (hh : 1 ≤ h) {Q : Set (Vec h)} (hQ : Body Q) (hi : cov Q = 1)
    {f : Vec h → ℝ} (hc : ConcaveOn ℝ Q f) (hn : ∀ x ∈ Q, 0 ≤ f x)
    (he : ∀ x ∈ Q, f (-x) = f x) (ha : avg Q f = 1)
    {L : ℝ} (hL : 0 < L) :
    (h : ℝ) - avg Q (fun x => f x * normSq x) ≤ Tail.scaledBound h L * Real.sqrt h :=
  Tail.dim_sub_avg_mul_normSq_le_scaledBound var (bulkSpeedBound drift var)
    hh hQ hi hc hn he ha hL

end Stationary

