-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Segments.Defs
public import Stationary.Inputs.Published
public import Stationary.Definitions

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h : ℕ} (D : ℝ → Set (Vec h)) (I : Set ℝ) (s : ℝ) (N : ℕ)

/-- Exponential tilt before integrating out the blocks. -/
def tilt (s : ℝ) (N : ℕ) (y : ℝ) : ℝ := Real.exp (-(N : ℝ) * s * y)

/-- Unnormalized parameter density with respect to volume restricted to I. -/
def weight (y : ℝ) : ℝ := tilt s N y * volume.real (D y) ^ N

def expect (f : ℝ → ℝ) : ℝ :=
  (∫ y in I, weight D s N y * f y) / ∫ y in I, weight D s N y

def A : Mat h := Matrix.of fun i j => expect D I s N (fun y => cov (D y) i j)

/-- The finite replication estimate in the original coordinates. -/
def Bound (M : Mat h) : Prop :=
  expect D I s N (fun y => variance (D y) (quad M)) +
    (N : ℝ) * (expect D I s N (fun y => (avg (D y) (quad M))^2) -
      (expect D I s N (fun y => avg (D y) (quad M)))^2) ≤
    5.49 * (M * A D I s N * (M * A D I s N)).trace

def blocks {N h : ℕ} (x : Vec (N*h)) (i : Fin N) (j : Fin h) : ℝ :=
  x (finProdFinEquiv (i,j))

def graph : Set (ℝ × Vec h) := {p | p.1 ∈ I ∧ p.2 ∈ D p.1}

/-- Parameter fiber at a block vector. -/
def fiber (x : Vec (N*h)) : Set ℝ := {y | y ∈ I ∧ ∀ i, blocks x i ∈ D y}

def marginal (x : Vec (N*h)) : ℝ := ∫ y in fiber D I N x, tilt s N y

def MarginalLogConcave : Prop :=
  let f := marginal D I s N
  ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

/-- Unnormalized form of quadratic variance after a linear change of coordinates. -/
def RawVariance : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Vec n → ℝ,
    (∀ x, 0 ≤ f x) → UpperSemicontinuous f → (∀ x, f (-x) = f x) →
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) →
    HasCompactSupport f → 0 < ∫ x, f x →
    ∀ C : Mat n, (∀ i j, (∫ x, x i * x j * f x) / (∫ x, f x) = C i j) →
    ∀ M : Mat n, M.IsSymm →
    (∫ x, (quad M x)^2 * f x) / (∫ x, f x) -
      ((∫ x, quad M x * f x) / (∫ x, f x))^2 ≤
      5.49 * (M * C * (M * C)).trace

end Stationary.Amplify
