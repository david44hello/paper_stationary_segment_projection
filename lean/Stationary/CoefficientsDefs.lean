-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.PerturbRatio

@[expose] public section
noncomputable section

open Segments
namespace Stationary.Coefficients
open Facet

variable {h : ℕ} (R : Rows h)

/-- Horizontal coefficient with exponent h and scale t/h. -/
def a : ℝ :=
  -(h : ℝ) * Perturb.cross R normSq /
    (Real.sqrt ((h : ℝ) + 1) * avg (B R) normSq)

/-- Quadratic coefficient of the vertical factor. -/
def b : ℝ :=
  3 * avg (B R) (fun x => (W R x - Perturb.P R) ^ 2) / ((h : ℝ) + 1) +
    avg (B R) (Perturb.midSq R)

/-- Cubic coefficient of the vertical factor. -/
def d : ℝ :=
  avg (B R) (fun x => (W R x - Perturb.P R) ^ 3) / Real.sqrt ((h : ℝ) + 1) ^ 3 +
    Perturb.cross R (Perturb.midSq R) / Real.sqrt ((h : ℝ) + 1)

end Stationary.Coefficients
