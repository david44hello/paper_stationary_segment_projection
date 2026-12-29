-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.ProductsBodyBlocks

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {n : ℕ} {V : Set (Vec n)} {w : Vec n} {b : ℝ}

/-- Generation of the fixed summand, before adding the variable generator. -/
def Generated (V : Set (Vec n)) (m : ℕ) : Prop :=
  ∃ a : Fin m → Vec n, V = zonotope a

theorem Generated.add {m : ℕ} (h : Generated V m) (w : Vec n) (hb : 0 < b) :
    Generated (addSegment V w b) (m+1) := by
  obtain ⟨a,rfl⟩ := h
  let c : Fin (m+1) → Vec n := Fin.cons (b • w) a
  refine ⟨c,?_⟩
  have hc : c ∘ (0 : Fin (m+1)).succAbove = a := by funext i; simp [c]
  rw [Zono.split c 0, hc, show c 0 = b • w from rfl, Zono.scale _ _ hb]

def embed (n : ℕ) : Vec n →ₗ[ℝ] Vec (n+1) := LinearMap.vecCons 0 LinearMap.id

theorem cylinder_eq (V : Set (Vec n)) :
    Zono.cylinder V = addSegment (embed n '' V) (vertical n) 1 := by
  ext x
  change (x 0 ∈ Icc (-1 : ℝ) 1 ∧ proj n x ∈ V) ↔ _
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨_,⟨proj n x,hy,rfl⟩,x 0,hx,?_⟩
    change x = pt (proj n x) 0 + x 0 • vertical n
    apply Geometry.ext <;> simp
  · rintro ⟨_,⟨y,hy,rfl⟩,t,ht,rfl⟩
    change (pt y 0 + t • vertical n) 0 ∈ Icc (-1 : ℝ) 1 ∧
      proj n (pt y 0 + t • vertical n) ∈ V
    simpa using And.intro ht hy

theorem Generated.cylinder {m : ℕ} (h : Generated V m) : Generated (Zono.cylinder V) (m+1) := by
  rw [cylinder_eq]
  apply Generated.add _ _ zero_lt_one
  obtain ⟨a,rfl⟩ := h
  exact ⟨_, Zono.image (embed n) a⟩

theorem line_generated : Generated (line 1) 1 := by
  refine ⟨fun _ => 1,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨x,Zono.mem_cube.mpr (fun i => ?_),?_⟩
    · rwa [Subsingleton.elim i 0]
    · ext i
      simp [Subsingleton.elim i 0]
  · rintro ⟨c,hc,rfl⟩
    simpa [line, Fin.sum_univ_one] using Zono.mem_cube.mp hc 0

theorem hexagon_generated {ε : ℝ} (he : 0 < ε) : Generated (hexagon 1 ε) 3 :=
  line_generated.cylinder.add (up 1) he

/-- The algebraic model realized in `m+2` coordinates, with exactly `m+3`
generators before adding the segment. -/
structure Realized (m : ℕ) (ε : ℝ) where
  V : Set (Vec (m+2))
  w : Vec (m+2)
  H : Mat (m+2)
  T : Mat (m+2)
  v : ℝ
  w_ne : w ≠ 0
  gen : Generated V (m+3)
  pencil : Pencil V w v (m+1 : ℝ) H T
  hd : ∀ u : ℝ, mainDet v (m+1 : ℝ) H T u =
    baseValue ε * ((1+2*u)^m * detPoly (epsilonCoeff ε) u)
  ha : ∀ u : ℝ, mainAdj v (m+1 : ℝ) H T w u =
    baseValue ε * ((m : ℝ) * (1+2*u)^(m-1) * detPoly (epsilonCoeff ε) u +
      (1+2*u)^m * adjPoly (epsilonCoeff ε) u)

variable {ε : ℝ} {m : ℕ}

def seed (he : 0 < ε) : Realized 0 ε where
  V := hexagon 1 ε
  w := planeDir ε
  H := planeH ε
  T := planeT ε
  v := 4*(1+2*ε)
  w_ne := by
    intro h
    have h1 : speed ε = 0 := by simpa [planeDir,pt] using congrFun h 1
    exact (speed_pos he.le).ne' h1
  gen := hexagon_generated he
  pencil := by simpa using plane_pencil he.le
  hd := by simpa using (plane_coeff he.le).1
  ha := by simpa using (plane_coeff he.le).2

theorem adj_power_step (m : ℕ) (l D A f : ℝ) :
    f * (l^m*D) + l * (f * ((m:ℝ)*l^(m-1)*D + l^m*A)) =
      f * (((m+1:ℕ):ℝ)*l^(m+1-1)*D + l^(m+1)*A) := by
  cases m with
  | zero => simp [mul_add, mul_comm, mul_left_comm]
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    ring

def Realized.step (R : Realized m ε) : Realized (m+1) ε where
  V := Zono.cylinder R.V
  w := up R.w
  H := enlarge 1 R.H
  T := enlarge ((m+1 : ℝ)+3) (R.H + R.T)
  v := 2*R.v
  w_ne := by intro h; simpa [up] using congrFun h 0
  gen := R.gen.cylinder
  pencil := by simpa only [Nat.cast_add,Nat.cast_one] using R.pencil.cylinder
  hd := by
    intro u
    rw [Nat.cast_add,Nat.cast_one,mainDet_enlarge,R.hd,pow_succ]
    ring
  ha := by
    intro u
    rw [Nat.cast_add,Nat.cast_one,mainAdj_enlarge,R.hd,R.ha]
    simpa only [Nat.cast_add,Nat.cast_one] using adj_power_step m (1+2*u)
      (detPoly (epsilonCoeff ε) u) (adjPoly (epsilonCoeff ε) u) (baseValue ε)

def buildProduct (he : 0 < ε) : ∀ m, Realized m ε
  | 0 => seed he
  | m+1 => (buildProduct he m).step

theorem Realized.value (R : Realized m ε) (hm : 1 ≤ m)
    (hb : 0 ≤ b) :
    iso (addSegment R.V R.w b) = invariant m ε (fraction (m+1 : ℝ) b) := by
  have hu : b / (1 + (m+1 : ℝ)*b) = q m * fraction (m+1 : ℝ) b := by
    unfold q fraction
    field_simp
  rw [R.pencil.value (by positivity) hb, R.hd, R.ha, hu, invariant,
    F_eq_factorized hm, factorized]
  dsimp only
  ring

end Stationary.Products
