-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Segments.ZonotopeBasic

@[expose] public section
noncomputable section

open Set Segments
namespace Stationary.FiveBody

/-- The four generators of the unperturbed prism. -/
def generators : Fin 4 → Vec 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![1/2, 5/2, 0], ![0, 0, 1]]

def V := zonotope generators
def dir (c : ℝ) : Vec 3 := ![1, 2/3, c]
def K (c b : ℝ) := addSegment V (dir c) b

/-- Unscaled coefficients of the first four columns and the signed
length on the last column. -/
@[ext] structure Coeff where
  u : ℝ
  v : ℝ
  d : ℝ
  z : ℝ
  t : ℝ

def Coeff.pt (c : ℝ) (a : Coeff) : Vec 3 :=
  ![a.u + a.d/2 + a.t, a.v + 5*a.d/2 + 2*a.t/3, a.z + c*a.t]

def Coeff.Valid (b : ℝ) (a : Coeff) :=
  a.u ∈ Icc (-1 : ℝ) 1 ∧ a.v ∈ Icc (-1 : ℝ) 1 ∧ a.d ∈ Icc (-1 : ℝ) 1 ∧
  a.z ∈ Icc (-1 : ℝ) 1 ∧ a.t ∈ Icc (-b) b

theorem mem_V {x : Vec 3} :
    x ∈ V ↔ ∃ u v d z : ℝ, u ∈ Icc (-1 : ℝ) 1 ∧ v ∈ Icc (-1 : ℝ) 1 ∧
      d ∈ Icc (-1 : ℝ) 1 ∧ z ∈ Icc (-1 : ℝ) 1 ∧
      x = ![u + d/2, v + 5*d/2, z] := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h := Zono.mem_cube.mp ha
    refine ⟨a 0, a 1, a 2, a 3, h 0, h 1, h 2, h 3, ?_⟩
    ext i
    fin_cases i <;> norm_num [generators, Fin.sum_univ_succ] <;> ring
  · rintro ⟨u, v, d, z, hu, hv, hd, hz, rfl⟩
    refine ⟨![u,v,d,z], Zono.mem_cube.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hu
      · exact hv
      · exact hd
      · exact hz
    · ext i
      fin_cases i <;> norm_num [generators, Fin.sum_univ_succ] <;> ring

theorem mem_K {c b : ℝ} {x : Vec 3} :
    x ∈ K c b ↔ ∃ a : Coeff, a.Valid b ∧ a.pt c = x := by
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    obtain ⟨u,v,d,z,hu,hv,hd,hz,rfl⟩ := mem_V.mp hy
    refine ⟨⟨u,v,d,z,t⟩, ⟨hu,hv,hd,hz,ht⟩, ?_⟩
    ext i
    fin_cases i <;> norm_num [Coeff.pt, dir] <;> ring
  · rintro ⟨⟨u,v,d,z,t⟩, ⟨hu,hv,hd,hz,ht⟩, rfl⟩
    refine ⟨_, mem_V.mpr ⟨u,v,d,z,hu,hv,hd,hz,rfl⟩, t, ht, ?_⟩
    ext i
    fin_cases i <;> norm_num [Coeff.pt, dir] <;> ring

namespace Coeff

/-- Minimize t first, then d. These are exactly the active constraints. -/
def Canonical (c b : ℝ) (a : Coeff) :=
  (a.t = -b ∨ (a.z = 1 ∧ 0 < c) ∨ (a.u = 1 ∧ a.d = 1) ∨
    (a.v = 1 ∧ a.d = 1) ∨ (a.u = 1 ∧ a.v = -1)) ∧
  (a.d = -1 ∨ a.u = 1 ∨ a.v = 1)

variable {c b : ℝ} {a a' : Coeff}

theorem min_t (ha : a.Canonical c b) (ha' : a'.Valid b) (he : a.pt c = a'.pt c) :
    a.t ≤ a'.t := by
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  norm_num [pt] at hx hy hz
  obtain ⟨hu,hv,hd,hz',ht⟩ := ha'
  rcases ha.1 with h | ⟨h,hc⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact h.symm ▸ ht.1
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hz, h, hz'.2]
  · linarith only [hx, hu.2, hd.2, h, h']
  · linarith only [hy, hv.2, hd.2, h, h']
  · linarith only [hx, hy, hu.2, hv.1, h, h']

theorem min_d (ha : a.Canonical c b) (ha' : a'.Valid b) (he : a.pt c = a'.pt c)
    (ht : a.t = a'.t) : a.d ≤ a'.d := by
  have hx := congrFun he 0
  have hy := congrFun he 1
  norm_num [pt] at hx hy
  rcases ha.2 with h | h | h
  · exact h.symm ▸ ha'.2.2.1.1
  · linarith only [hx, ht, h, ha'.1.2]
  · linarith only [hy, ht, h, ha'.2.1.2]

theorem unique (ha : a.Valid b) (ha' : a'.Valid b) (h : a.Canonical c b)
    (h' : a'.Canonical c b) (he : a.pt c = a'.pt c) : a = a' := by
  have ht := le_antisymm (min_t h ha' he) (min_t h' ha he.symm)
  have hd := le_antisymm (min_d h ha' he ht) (min_d h' ha he.symm ht.symm)
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  norm_num [pt, ht, hd] at hx hy hz
  exact Coeff.ext hx hy hd hz ht
/-- The three pairs of opposite supporting lines describe the hexagon.
Choose the least feasible coefficient of its diagonal generator. -/
theorem planar_lift {X Y : ℝ} (hX : X ∈ Icc (-(3/2 : ℝ)) (3/2))
    (hY : Y ∈ Icc (-(7/2 : ℝ)) (7/2)) (hD : 5*X-Y ∈ Icc (-6 : ℝ) 6) :
    ∃ u v d : ℝ, u ∈ Icc (-1 : ℝ) 1 ∧ v ∈ Icc (-1 : ℝ) 1 ∧ d ∈ Icc (-1 : ℝ) 1 ∧
      X = u+d/2 ∧ Y = v+5*d/2 ∧ (d = -1 ∨ u = 1 ∨ v = 1) := by
  let d := max (-1) (max (2*X-2) ((2*Y-2)/5))
  have hl : -1 ≤ d := le_max_left ..
  have hx : 2*X-2 ≤ d := le_max_of_le_right (le_max_left ..)
  have hy : (2*Y-2)/5 ≤ d := le_max_of_le_right (le_max_right ..)
  have hu : d ≤ 2*X+2 := by
    simp only [d, max_le_iff]
    exact ⟨by linarith [hX.1], by constructor <;> linarith [hD.1]⟩
  have hv : d ≤ (2*Y+2)/5 := by
    simp only [d, max_le_iff]
    exact ⟨by linarith [hY.1], by constructor <;> linarith [hD.2]⟩
  have hd : d ≤ 1 := by
    simp only [d, max_le_iff]
    exact ⟨by norm_num, by constructor <;> linarith [hX.2, hY.2]⟩
  refine ⟨X-d/2, Y-5*d/2, d, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨hl,hd⟩, by ring, by ring, ?_⟩
  rcases (max_choice (-1) (max (2*X-2) ((2*Y-2)/5))) with h | h
  · exact Or.inl h
  right
  change d = _ at h
  rcases max_choice (2*X-2) ((2*Y-2)/5) with he | he
  · left; linarith only [h, he]
  · right; linarith only [h, he]

theorem vertical_bound (hc : 0 ≤ c) (ha : a.Valid b) :
    ∃ r : ℝ, r ≤ a.t ∧ (∀ t, r ≤ t → a.z+c*a.t-c*t ≤ 1) ∧
      (r = -b ∨ (a.z+c*a.t-c*r = 1 ∧ 0 < c)) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    exact ⟨-b, ha.2.2.2.2.1, fun _ _ => by simpa using ha.2.2.2.1.2, Or.inl rfl⟩
  refine ⟨(a.z+c*a.t-1)/c, (div_le_iff₀ h).mpr ?_, ?_, Or.inr ⟨?_,h⟩⟩
  · linarith [ha.2.2.2.1.2]
  · intro t ht
    linarith [(div_le_iff₀ h).mp ht]
  · field_simp
    ring

set_option maxHeartbeats 1000000 in
theorem canonical_exists (hc : 0 ≤ c) (ha : a.Valid b) :
    ∃ a' : Coeff, a'.Valid b ∧ a'.Canonical c b ∧ a'.pt c = a.pt c := by
  obtain ⟨r, hr, hr', hr''⟩ := vertical_bound hc ha
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩,⟨hd,hd'⟩,⟨hz,hz'⟩,⟨ht,ht'⟩⟩ := ha
  let X := a.u + a.d/2 + a.t
  let Y := a.v + 5*a.d/2 + 2*a.t/3
  let R := X-3/2
  let S := (Y-7/2)*3/2
  let T := (5*X-Y-6)*3/13
  let t := max (max (-b) r) (max R (max S T))
  have hle : t ≤ a.t := by
    simp only [t, max_le_iff, R, S, T, X, Y]
    refine ⟨⟨ht, hr⟩, ?_, ?_, ?_⟩ <;> linarith
  have hge : max (max (-b) r) (max R (max S T)) ≤ t := le_rfl
  simp only [max_le_iff, R, S, T] at hge
  have hx : X-t ∈ Icc (-(3/2 : ℝ)) (3/2) := by
    constructor
    · dsimp [X]; linarith
    · linarith only [hge.2.1]
  have hy : Y-2*t/3 ∈ Icc (-(7/2 : ℝ)) (7/2) := by
    constructor
    · dsimp [Y]; linarith
    · linarith only [hge.2.2.1]
  have hD : 5*(X-t)-(Y-2*t/3) ∈ Icc (-6 : ℝ) 6 := by
    constructor
    · dsimp [X,Y]; linarith
    · linarith only [hge.2.2.2]
  obtain ⟨u,v,d,hu₁,hv₁,hd₁,h₁,h₂,h₃⟩ := planar_lift hx hy hD
  refine ⟨⟨u,v,d,a.z+c*a.t-c*t,t⟩, ⟨hu₁,hv₁,hd₁,⟨?_,hr' t hge.1.2⟩,
    ⟨hge.1.1,hle.trans ht'⟩⟩, ⟨?_,h₃⟩, ?_⟩
  · dsimp only
    linarith only [hz, mul_le_mul_of_nonneg_left hle hc]
  · dsimp only
    have H : t = max (-b) r ∨ t = max R (max S T) := max_choice ..
    rcases H with h | h
    · rcases max_choice (-b) r with e | e
      · exact Or.inl (h.trans e)
      rw [h.trans e]
      exact hr''.imp_right fun H => Or.inl H
    rcases max_choice R (max S T) with e | e
    · have eq : t = X-3/2 := h.trans e
      exact Or.inr (Or.inr (Or.inl ⟨by linarith only [eq,h₁,hd₁.2,hu₁.2],
        by linarith only [eq,h₁,hd₁.2,hu₁.2]⟩))
    rcases max_choice S T with e' | e'
    · have eq : t = (Y-7/2)*3/2 := h.trans (e.trans e')
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [eq,h₂,hd₁.2,hv₁.2],
        by linarith only [eq,h₂,hd₁.2,hv₁.2]⟩)))
    · have eq : t = (5*X-Y-6)*3/13 := h.trans (e.trans e')
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith only [eq,h₁,h₂,hv₁.1,hu₁.2],
        by linarith only [eq,h₁,h₂,hv₁.1,hu₁.2]⟩)))
  · ext i
    dsimp [X,Y] at h₁ h₂
    fin_cases i <;> norm_num [pt] <;> linarith only [h₁,h₂]

end Coeff
end Stationary.FiveBody
