-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Inputs.Published
public import Segments.ChordDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

/-- For a segment family, the base dimension is h and the body lies in dimension h+1.
The rows of P are orthonormal and annihilate the nonzero segment direction. -/
structure Family (h : ℕ) where
  V : Set (Vec (h+1))
  w : Vec (h+1)
  P : Matrix (Fin h) (Fin (h+1)) ℝ
  compact : IsCompact V
  convex : Convex ℝ V
  symm : ∀ x, x ∈ V ↔ -x ∈ V
  ne : w ≠ 0
  projection : Projection w P

namespace Family

variable {h : ℕ} (F : Family h)

def K (b : ℝ) := addSegment F.V F.w b
def B := F.P.mulVec '' F.V
def value (b : ℝ) := iso (F.K b)
def fraction (b : ℝ) := volume.real F.V / volume.real (F.K b)
def ratio (b : ℝ) := F.value b / iso F.B

def regular (b : ℝ) : Prop := 0 < b ∧ (interior (F.K b)).Nonempty
def stationary (b : ℝ) : Prop := F.regular b ∧ HasDerivAt F.value 0 b
def strictMaximum (b : ℝ) : Prop :=
  F.stationary b ∧ ∀ t : ℝ, 0 ≤ t → t ≠ b → F.value t < F.value b

def feasible (b : ℝ) : Prop :=
  F.stationary b ∧ ¬ Prism (F.K b) F.w ∧ iso F.B ≤ F.value b

def strong (b : ℝ) : Prop :=
  F.feasible b ∧ F.strictMaximum b ∧ iso F.B < F.value b

/-- The summand V has m generators. The varying generator bw is the (m+1)st. -/
def generatedBy (m : ℕ) : Prop := ∃ a : Fin m → Vec (h+1), F.V = zonotope a

end Family

/-- Include one to implement the convention for the empty infimum.
Every deletion fraction belongs to [0,1]. -/
def threshold (h : ℕ) (strict : Bool) : ℝ :=
  sInf (insert 1 {q : ℝ | ∃ (F : Family h) (b : ℝ),
    (if strict then Body F.V ∧ F.strong b else F.feasible b) ∧ q = F.fraction b})

def scaled (strict : Bool) (h : ℕ) : ℝ := Real.sqrt (h+1) * threshold h strict

def Root (s : ℝ) : Prop := s ∈ Ioo (0 : ℝ) 1 ∧ 2*s = -Real.log (1-s)

/-- Theorem 1.1, indexed by the base dimension h=n−1. -/
def ThresholdLaw : Prop :=
  ∃ s₀ : ℝ, Root s₀ ∧ (∀ s, Root s → s = s₀) ∧
    2.064 < 2*s₀ / Real.sqrt 0.596 ∧
    2*s₀ / Real.sqrt 0.596 ≤ liminf (scaled false) atTop ∧
    liminf (scaled false) atTop ≤ limsup (scaled false) atTop ∧
    limsup (scaled false) atTop ≤ limsup (scaled true) atTop ∧
    limsup (scaled true) atTop < 4.38

/-- In each sufficiently large dimension one body realizes both
sequence entries, its invariant and its ratio to the projected invariant. -/
def ProductExamples : Prop :=
  ∃ I R : ℕ → ℝ, Tendsto I atTop (𝓝 1) ∧
    Tendsto (fun h : ℕ => R h / ((h+1) / Real.exp 2)) atTop (𝓝 1) ∧
    ∀ᶠ h : ℕ in atTop, ∃ (F : Family h) (b : ℝ),
      F.generatedBy (h+2) ∧ Body F.V ∧ F.strong b ∧ I h = F.value b ∧ R h = F.ratio b

def FiveExample : Prop :=
  ∃ (F : Family 2) (b : ℝ), F.generatedBy 4 ∧ Body F.V ∧ F.strong b ∧ F.fraction b < 0.976

def LinearBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 1 ≤ h → ∀ (F : Family h) (b : ℝ),
    F.stationary b → F.ratio b ≤ C * (h+1)

def NoReversal : Prop :=
  ∀ {h m : ℕ}, 2 ≤ h → m ≤ h+1 → ∀ (F : Family h), F.generatedBy m →
    ∀ b, F.stationary b → F.value b ≤ iso F.B

/-- Theorem 1.2, including the example in dimension three. -/
def LossLaw : Prop := LinearBound ∧ ProductExamples ∧ FiveExample ∧ NoReversal

/-- Proposition 6.1. The strict minimum is taken among all positive lengths. -/
def OneExtra : Prop :=
  ∀ {h m : ℕ}, m ≤ h+1 → ∀ (F : Family h), F.generatedBy m →
    (∃ b, F.regular b) → (∀ b, 0 < b → Prism (F.K b) F.w) ∨
    ∃ b, F.stationary b ∧ (∀ t, F.stationary t → t = b) ∧ F.value b < iso F.B ∧
      ∀ t, 0 < t → t ≠ b → F.value b < F.value t

/-- Proposition 3.1 with uniform error for every positive ε. -/
def Weighted : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ Q : Set (Vec h), Body Q → cov Q = 1 →
    ∀ f : Vec h → ℝ, ConcaveOn ℝ Q f → (∀ x ∈ Q, 0 ≤ f x) →
    (∀ x ∈ Q, f (-x) = f x) → avg Q f = 1 →
    (h : ℝ) - avg Q (fun x => f x * normSq x) ≤ (Real.sqrt 0.596 + ε) * Real.sqrt h

def Interpolates {h : ℕ} (B : ℝ → Set (Vec h)) (J : Set ℝ) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, ∀ x ∈ B s, ∀ y ∈ B t, ∀ a b : ℝ,
    0 ≤ a → 0 ≤ b → a+b = 1 → a • x + b • y ∈ B (a*s+b*t)

def Expansion (f : ℝ → ℝ) (t p q : ℝ) : Prop :=
  Tendsto (fun y => (f (t+y) - f t - p*y - q*y^2/2)/y^2) (𝓝[≠] 0) (𝓝 0)

/-- Proposition 2.1 on an open interval of interpolating origin-symmetric convex bodies
of positive dimension. Assume a second-order log-volume expansion and differentiable
covariance at the chosen point. A real symmetric test M here corresponds
to C^(1/2) M C^(1/2) after whitening. All symmetric tests are obtained this way. -/
def Drift : Prop :=
  ∀ {h : ℕ}, 1 ≤ h → ∀ (B : ℝ → Set (Vec h)) (J : Set ℝ), IsOpen J → Convex ℝ J →
    (∀ t ∈ J, Body (B t)) → Interpolates B J → ∀ t ∈ J, ∀ (p q : ℝ) (C' : Mat h),
    Expansion (fun s => Real.log (volume.real (B s))) t p q →
    (∀ i j, HasDerivAt (fun s => cov (B s) i j) (C' i j) t) →
    ∀ M : Mat h, M.IsSymm →
    let A := M * cov (B t)
    let k := -q - p^2/h
    let d := (M * C').trace - 2*p*A.trace/h
    0 ≤ k ∧ (k = 0 → d = 0) ∧
      variance (B t) (quad M) + 4*A.trace^2/h + d^2/k ≤ 5.49 * (A*A).trace

/-- Proposition 5.1 for an isotropic origin-symmetric convex body of dimension
at least two and any unit direction. The stationary consequence is LinearBound. -/
def EndpointBounds : Prop :=
  ∀ {h : ℕ}, 1 ≤ h → ∀ K : Set (Vec (h+1)), Body K → cov K = 1 →
    ∀ (e : Vec (h+1)) (P : Matrix (Fin h) (Fin (h+1)) ℝ), normSq e = 1 → Projection e P →
    let B := P.mulVec '' K
    let p := volume.real K / (2 * volume.real B)
    ∃ D : ℝ, HasDerivWithinAt (fun t => Real.log (iso (addSegment K e t))) (D/p) (Ici 0) 0 ∧
      3/p^2 * Real.exp (-D-3) ≤ iso K / iso B ∧ iso K / iso B ≤ 3/p^2 * Real.exp (1.46-D)

end Stationary
