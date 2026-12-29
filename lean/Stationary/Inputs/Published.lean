-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Inputs

/-- Goel, Theorem 1.1, doi:10.5281/zenodo.25677927, even isotropic
log-concave probability densities and real symmetric test matrices. -/
abbrev QuadraticVariance := Published.VarianceBound

/-- Goel, doi:10.5281/zenodo.25681778, Theorem 5.1 in codimension one,
specialized to uniform laws as in Theorem 4.1. -/
def ProjectionVolume : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {h : ℕ}, 1 ≤ h → ∀ K : Set (Vec (h+1)), Body K → cov K = 1 →
    ∀ (e : Vec (h+1)) (P : Matrix (Fin h) (Fin (h+1)) ℝ), normSq e = 1 →
      Projection e P → volume.real (P.mulVec '' K) / volume.real K ≤ A * Real.sqrt (h+1)

end Inputs

end Stationary
