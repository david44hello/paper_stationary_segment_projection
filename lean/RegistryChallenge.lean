-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- A full dimensional, origin-symmetric convex body. -/
structure Body (K : Set (Vec n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  symm : ∀ x, x ∈ K ↔ -x ∈ K
  full : (interior K).Nonempty

def avg (K : Set (Vec n)) (f : Vec n → ℝ) : ℝ :=
  (∫ x in K, f x) / volume.real K

/-- Second moments, equal to covariance for origin-symmetric bodies. -/
def cov (K : Set (Vec n)) : Mat n :=
  Matrix.of fun i j => avg K (fun x => x i * x j)

def variance (K : Set (Vec n)) (f : Vec n → ℝ) : ℝ :=
  avg K (fun x => f x ^ 2) - (avg K f) ^ 2

def quad (N : Mat n) (x : Vec n) : ℝ := dotProduct x (N.mulVec x)
def normSq (x : Vec n) : ℝ := dotProduct x x
/-- In dimension n use 12ⁿ times the covariance determinant divided by squared volume on full-dimensional origin-symmetric bodies. -/
def iso (K : Set (Vec n)) : ℝ :=
  12 ^ n * (cov K).det / volume.real K ^ 2

def cube (n : ℕ) : Set (Vec n) := Icc (fun _ => -1) (fun _ => 1)

def zonotope {m : ℕ} (a : Fin m → Vec n) : Set (Vec n) :=
  (fun c : Vec m => ∑ i, c i • a i) '' cube m

def addSegment (V : Set (Vec n)) (e : Vec n) (b : ℝ) : Set (Vec n) :=
  {x | ∃ v ∈ V, ∃ t ∈ Icc (-b) b, x = v + t • e}

/-- For nonzero e the rows give orthonormal coordinates for the
orthogonal projection onto the perpendicular complement of e. -/
def Projection {h : ℕ} (e : Vec (h + 1)) (B : Matrix (Fin h) (Fin (h+1)) ℝ) : Prop :=
  B.mulVec e = 0 ∧ B * B.transpose = 1

def Prism (K : Set (Vec n)) (e : Vec n) : Prop :=
  ∃ (S : Set (Vec n)) (l : Vec n →ₗ[ℝ] ℝ) (b : ℝ),
    IsCompact S ∧ Convex ℝ S ∧ l e = 1 ∧ (∀ x ∈ S, l x = 0) ∧
    0 < b ∧ K = addSegment S e b

namespace Published

/-- Theorem 1.1 of Goel, *The sharp slicing conjecture for symmetric convex bodies
and its entropy form stand or fall together, equality cases included*, version 2,
doi:10.5281/zenodo.25677927. Here f denotes the upper semicontinuous representative.
Evenness makes the second moments the covariance entries. -/
def VarianceBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Vec n → ℝ,
    (∀ x, 0 ≤ f x) → UpperSemicontinuous f → (∀ x, f (-x) = f x) →
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) →
    (∫ x, f x) = 1 →
    (∀ i j, (∫ x, x i * x j * f x) = if i = j then (1 : ℝ) else 0) →
    ∀ N : Mat n, N.IsSymm →
    (∫ x, (quad N x - ∫ y, quad N y * f y)^2 * f x) ≤ (549/100) * (N*N).trace

end Published

end Segments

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


theorem theorem_1_1 (variance : Inputs.QuadraticVariance) : ThresholdLaw := by
  sorry

theorem theorem_1_2 (variance : Inputs.QuadraticVariance)
    (projection : Inputs.ProjectionVolume) : LossLaw := by
  sorry

theorem proposition_2_1 (variance : Inputs.QuadraticVariance) : Drift := by
  sorry

theorem proposition_3_1 (variance : Inputs.QuadraticVariance) : Weighted := by
  sorry

theorem proposition_5_1 (variance : Inputs.QuadraticVariance) : EndpointBounds := by
  sorry

theorem proposition_6_1 : OneExtra := by
  sorry

end Stationary
