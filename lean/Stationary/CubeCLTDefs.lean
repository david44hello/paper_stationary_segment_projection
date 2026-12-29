-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace Stationary.CubeCLT

/-- Coordinates are C, Z and the standardized midpoint √(3/n) m. -/
abbrev Triple := ℝ × ℝ × ℝ

def W (x : Triple) : ℝ := x.1 - 2 * x.2.1

def region : Set Triple := {x | 0 ≤ W x}

def condAvg (μ : Measure Triple) (f : Triple → ℝ) : ℝ :=
  (∫ x in region, f x ∂μ) / μ.real region

def condCov (μ : Measure Triple) (f g : Triple → ℝ) : ℝ :=
  condAvg μ (fun x => f x * g x) - condAvg μ f * condAvg μ g

def limitLaw : Measure Triple :=
  (expMeasure 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- One free coordinate, uniform on [-1,1]. -/
def unif : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Icc (-1) 1)

def radius (n : ℕ) (e : ℝ) : ℝ := Real.exp (-e / ((n : ℝ) - 1))

/-- Full dimension n. s and q sum the free coordinates and their squares.
The pins +1 and -1 contribute 0 and 2 respectively. -/
def boundary (n : ℕ) (e s q : ℝ) : Triple :=
  let p := radius n e
  ((n : ℝ) * (1 - p),
    (3 * (p^2 * (q + 2 - s^2 / n)) - n) / Real.sqrt (4 * n / 5),
    Real.sqrt (3 / (n : ℝ)) * (p * s))

variable {Ω : Type*} [MeasurableSpace Ω]

def stats (X : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ × Ω) : Triple :=
  boundary n x.1 (∑ i ∈ Finset.range (n - 2), X i x.2)
    (∑ i ∈ Finset.range (n - 2), (X i x.2)^2)

/-- Draw the exponential independently of the array. -/
def law (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Measure Triple :=
  ((expMeasure 1).prod P).map (stats X n)

/-- A continuous test function of at most polynomial growth. -/
def PolyGrowth (f : Triple → ℝ) : Prop :=
  Continuous f ∧ ∃ (K : ℝ) (d : ℕ), ∀ x, |f x| ≤ K * (1 + ‖x‖)^d

/-- The same statistics on the finite box. Here d is the number of free entries. -/
def finiteStats (d : ℕ) (ω : ℝ × (Fin d → ℝ)) : Triple :=
  boundary (d+2) ω.1 (∑ i, ω.2 i) (∑ i, (ω.2 i)^2)

/-- Product distribution for one facet before conditioning, in full dimension d+2. -/
def finiteLaw (d : ℕ) : Measure Triple :=
  ((expMeasure 1).prod (Measure.pi fun _ : Fin d => unif)).map (finiteStats d)

end Stationary.CubeCLT
