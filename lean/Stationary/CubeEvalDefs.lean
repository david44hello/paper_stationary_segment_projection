-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace Stationary.CubeEval

def c : ℝ := 1 / Real.sqrt (2 * Real.pi)

def M : ℝ :=
  Real.exp 2 * (1 / 2 - c * ∫ t in (0 : ℝ)..2, Real.exp (-t^2 / 2))

def P : ℝ := 1 / 2 + M

def pstar : ℝ := 1 + 2 * c / P

def β : ℝ := 2 / Real.sqrt 5 * ((1 - 2 * M * (pstar - 1)) / P)

end Stationary.CubeEval
