-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Segments.Defs
public import Stationary.CubeCLTDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Facet

abbrev Rows (h : ℕ) := Matrix (Fin h) (Fin (h + 1)) ℝ

variable {h : ℕ} (R : Rows h)

/-- Orthonormal coordinates on the plane normal to the diagonal. -/
def Frame : Prop := Projection (fun _ => 1) R

def lift (x : Vec h) : Vec (h + 1) := R.transpose.mulVec x

def hi (x : Vec h) : ℝ := Finset.univ.sup' Finset.univ_nonempty (lift R x)
def lo (x : Vec h) : ℝ := Finset.univ.inf' Finset.univ_nonempty (lift R x)

def p (x : Vec h) : ℝ := (hi R x - lo R x) / 2
def m (x : Vec h) : ℝ := -((h : ℝ) + 1) * (hi R x + lo R x) / 2
def C (x : Vec h) : ℝ := ((h : ℝ) + 1) * (1 - p R x)
def Z (x : Vec h) : ℝ :=
  (3 * normSq x - ((h : ℝ) + 1)) / Real.sqrt (4 * ((h : ℝ) + 1) / 5)
def W (x : Vec h) : ℝ := C R x - 2 * Z x
def B0 : Set (Vec h) := {x | p R x ≤ 1}
def B : Set (Vec h) := {x ∈ B0 R | 0 ≤ W R x}

def triple (x : Vec h) : CubeCLT.Triple :=
  (C R x, Z x, Real.sqrt (3 / ((h : ℝ) + 1)) * m R x)

def uniform (K : Set (Vec h)) : Measure (Vec h) :=
  (volume K)⁻¹ • volume.restrict K

end Stationary.Facet
