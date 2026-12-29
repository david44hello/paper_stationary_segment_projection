-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FiveBodyTile
public import Stationary.FiveBodyCoeff

@[expose] public section
noncomputable section

open Set MeasureTheory Segments Matrix
namespace Stationary.FiveBody

/-! In order, the nine tiles come from the lower translate of the prism,
the extrusion of its top, and the three side facets facing the direction.
The planar hexagon in each of the first two groups splits into three
parallelograms. -/

def chart (b : ℝ) (x : Vec 3) : Fin 9 → Coeff :=
  ![⟨x 0,x 1,-1,x 2,-b⟩, ⟨1,x 1,x 0,x 2,-b⟩, ⟨x 0,1,x 1,x 2,-b⟩,
    ⟨x 0,x 1,-1,1,b*x 2⟩, ⟨1,x 1,x 0,1,b*x 2⟩, ⟨x 0,1,x 1,1,b*x 2⟩,
    ⟨1,x 0,1,x 1,b*x 2⟩, ⟨x 0,1,1,x 1,b*x 2⟩, ⟨1,-1,x 0,x 1,b*x 2⟩]

def edge (c b : ℝ) : Fin 9 → Mat 3 :=
  ![!![1,0,0; 0,1,0; 0,0,1], !![1/2,0,0; 5/2,1,0; 0,0,1], !![1,1/2,0; 0,5/2,0; 0,0,1],
    !![1,0,b; 0,1,2*b/3; 0,0,c*b], !![1/2,0,b; 5/2,1,2*b/3; 0,0,c*b],
    !![1,1/2,b; 0,5/2,2*b/3; 0,0,c*b], !![0,0,b; 1,0,2*b/3; 0,1,c*b],
    !![1,0,b; 0,0,2*b/3; 0,1,c*b], !![1/2,0,b; 5/2,0,2*b/3; 0,1,c*b]]

def center (c b : ℝ) : Fin 9 → Vec 3 :=
  ![![-1/2-b,-5/2-2*b/3,-c*b], ![1-b,-2*b/3,-c*b], ![-b,1-2*b/3,-c*b],
    ![-1/2,-5/2,1], ![1,0,1], ![0,1,1],
    ![3/2,5/2,0], ![1/2,7/2,0], ![1,-1,0]]

def weight (c b : ℝ) : Fin 9 → ℝ :=
  ![1, 1/2, 5/2, c*b, c*b/2, 5*c*b/2, b, 2*b/3, 13*b/6]

variable {c b : ℝ}

set_option maxHeartbeats 1500000 in
theorem chart_eq (c b : ℝ) (k : Fin 9) (x : Vec 3) :
    (chart b x k).pt c = edge c b k *ᵥ x + center c b k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    norm_num [Coeff.pt, chart, edge, center, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem weight_eq (hc : 0 ≤ c) (hb : 0 ≤ b) (k : Fin 9) :
    |(edge c b k).det| = weight c b k := by
  have he : (edge c b k).det = if k = 7 then -weight c b k else weight c b k := by
    rw [Matrix.det_fin_three]
    fin_cases k <;> norm_num [edge, weight] <;> ring
  have hp : 0 ≤ weight c b k := by
    fin_cases k <;> norm_num [weight] <;> positivity
  rw [he]
  split <;> simp [abs_of_nonneg hp]

theorem chart_valid (hb : 0 ≤ b) (x : Vec 3) (hx : x ∈ cube 3) (k : Fin 9) :
    (chart b x k).Valid b := by
  have h := Zono.mem_cube.mp hx
  have ht : b*x 2 ∈ Icc (-b) b := by
    constructor <;> nlinarith [(h 2).1,(h 2).2]
  have hl : -b ∈ Icc (-b) b := ⟨le_rfl, by linarith⟩
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  fin_cases k <;> simp [Coeff.Valid, chart, h, ht, hl, hp, hm]

theorem scaled_coord {t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Icc (-b) b) :
    ∃ r ∈ Icc (-1 : ℝ) 1, b*r = t := by
  rcases hb.eq_or_lt with e | h
  · subst b
    exact ⟨0, by norm_num, by linarith [ht.1, ht.2]⟩
  exact ⟨t/b, ⟨(le_div_iff₀ h).mpr (by linarith [ht.1]),
    (div_le_iff₀ h).mpr (by linarith [ht.2])⟩, mul_div_cancel₀ _ h.ne'⟩

theorem cube_vec {u v r : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (hr : r ∈ Icc (-1 : ℝ) 1) : ![u,v,r] ∈ cube 3 := by
  apply Zono.mem_cube.mpr
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact hr

theorem chart_cover (hb : 0 ≤ b) {a : Coeff} (ha : a.Valid b) (hc : a.Canonical c b) :
    ∃ k : Fin 9, ∃ x ∈ cube 3, chart b x k = a := by
  obtain ⟨hu,hv,hd,hz,ht⟩ := ha
  obtain ⟨r,hr,he⟩ := scaled_coord hb ht
  obtain ⟨h,h'⟩ := hc
  rcases h with h | ⟨h,_⟩ | ⟨h,h₁⟩ | ⟨h,h₁⟩ | ⟨h,h₁⟩
  · rcases h' with e | e | e
    · refine ⟨0,_,cube_vec hu hv hz,?_⟩
      exact Coeff.ext rfl rfl e.symm rfl h.symm
    · refine ⟨1,_,cube_vec hd hv hz,?_⟩
      exact Coeff.ext e.symm rfl rfl rfl h.symm
    · refine ⟨2,_,cube_vec hu hd hz,?_⟩
      exact Coeff.ext rfl e.symm rfl rfl h.symm
  · rcases h' with e | e | e
    · refine ⟨3,_,cube_vec hu hv hr,?_⟩
      exact Coeff.ext rfl rfl e.symm h.symm he
    · refine ⟨4,_,cube_vec hd hv hr,?_⟩
      exact Coeff.ext e.symm rfl rfl h.symm he
    · refine ⟨5,_,cube_vec hu hd hr,?_⟩
      exact Coeff.ext rfl e.symm rfl h.symm he
  · refine ⟨6,_,cube_vec hv hz hr,?_⟩
    exact Coeff.ext h.symm rfl h₁.symm rfl he
  · refine ⟨7,_,cube_vec hu hz hr,?_⟩
    exact Coeff.ext rfl h.symm h₁.symm rfl he
  · refine ⟨8,_,cube_vec hd hz hr,?_⟩
    exact Coeff.ext h.symm h₁.symm rfl rfl he

theorem cover (hc : 0 ≤ c) (hb : 0 ≤ b) :
    K c b = ⋃ k, tile (edge c b k) (center c b k) := by
  ext y
  rw [mem_K, mem_iUnion]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨a',ha',hn,he⟩ := Coeff.canonical_exists hc ha
    obtain ⟨k,x,hx,rfl⟩ := chart_cover hb ha' hn
    exact ⟨k,x,hx,(chart_eq c b k x).symm.trans he⟩
  · rintro ⟨k,x,hx,rfl⟩
    exact ⟨_,chart_valid hb x hx k,chart_eq c b k x⟩

/-- On the interiors the active constraints identify the tile uniquely. -/
def index (b : ℝ) (a : Coeff) : Fin 9 :=
  if a.t = -b then (if a.d = -1 then 0 else if a.u = 1 then 1 else 2)
  else if a.z = 1 then (if a.d = -1 then 3 else if a.u = 1 then 4 else 5)
  else if a.d = 1 then (if a.u = 1 then 6 else 7) else 8

set_option maxHeartbeats 1000000 in
theorem chart_strict (hc : 0 ≤ c) (hb : 0 ≤ b) (x : Vec 3)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (k : Fin 9) (hk : (edge c b k).det ≠ 0) :
    (chart b x k).Canonical c b ∧ index b (chart b x k) = k := by
  have hw : weight c b k ≠ 0 := by rw [← weight_eq hc hb]; exact abs_ne_zero.mpr hk
  have hp : ∀ i, x i ≠ 1 := fun i => (hx i).2.ne
  have hm : ∀ i, x i ≠ -1 := fun i => (hx i).1.ne'
  have ht : 0 < b → b*x 2 ≠ -b := by
    intro h
    exact ne_of_gt (by nlinarith [(hx 2).1])
  fin_cases k
  all_goals norm_num [weight] at hw
  all_goals first
    | solve | norm_num [chart, Coeff.Canonical, index, hp, hm]
    | have h₁ : 0 < b := lt_of_le_of_ne hb (by intro h; subst b; simp at hw)
      have h₂ := ht h₁
      first
      | solve | norm_num [chart, Coeff.Canonical, index, hp, hm, h₂]
      | have h₃ : 0 < c := lt_of_le_of_ne hc (by intro h; subst c; simp at hw)
        norm_num [chart, Coeff.Canonical, index, hp, hm, h₂, h₃]

theorem interior_index (hc : 0 ≤ c) (hb : 0 ≤ b) (k : Fin 9) (y : Vec 3)
    (hy : y ∈ interior (tile (edge c b k) (center c b k))) :
    ∃ a : Coeff, a.Valid b ∧ a.Canonical c b ∧ a.pt c = y ∧ index b a = k := by
  obtain ⟨hk,x,hx,rfl⟩ := tile_interior hy
  obtain ⟨ha,he⟩ := chart_strict hc hb x hx k hk
  exact ⟨_,chart_valid hb x (Zono.mem_cube.mpr fun i => Ioo_subset_Icc_self (hx i)) k,
    ha,chart_eq c b k x,he⟩

theorem integral_K (hc : 0 ≤ c) (hb : 0 ≤ b) {f : Vec 3 → ℝ} (hf : Continuous f) :
    (∫ x in K c b, f x) = ∑ k, ∫ x in tile (edge c b k) (center c b k), f x := by
  refine integral_tiles _ _ (cover hc hb) ?_ hf
  intro i j y hi hj
  obtain ⟨a,ha,hn,he,hi⟩ := interior_index hc hb i y hi
  obtain ⟨a',ha',hn',he',hj⟩ := interior_index hc hb j y hj
  rw [← hi, ← hj, Coeff.unique ha ha' hn hn' (he.trans he'.symm)]

end Stationary.FiveBody
