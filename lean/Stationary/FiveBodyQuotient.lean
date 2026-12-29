-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FiveBodyCoeff
public import Stationary.Five
public import Segments.ZonotopeProduct

@[expose] public section
noncomputable section

open Set Segments Matrix
namespace Stationary.FiveBody

/-! Project onto the horizontal plane along w. The resulting planar set
is the original hexagon extended by 11/2 times the horizontal part of w.
The horizontal extension of V is a prism over this set. A shear sends
its vertical generator to (11/2) w and fixes the horizontal plane. -/

def flatten : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun x := x - (11/2*x 2) • Five.w
  map_add' x y := by simp only [Pi.add_apply, mul_add, add_smul]; abel
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    rw [mul_left_comm]

def shear : Vec 3 ≃ₗ[ℝ] Vec 3 where
  toFun x := x + (11/2*x 2) • dir 0
  invFun x := x - (11/2*x 2) • dir 0
  left_inv x := by
    simp only [Pi.add_apply, Pi.smul_apply, show dir 0 2 = 0 from rfl,
      smul_zero, add_zero, add_sub_cancel_right]
  right_inv x := by
    simp only [Pi.sub_apply, Pi.smul_apply, show dir 0 2 = 0 from rfl,
      smul_zero, sub_zero, sub_add_cancel]
  map_add' x y := by simp only [Pi.add_apply, mul_add, add_smul]; abel
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    rw [mul_left_comm]

def oblique := addSegment (flatten '' V) Five.w (11/2)

theorem oblique_prism : Prism oblique Five.w := by
  let l : Vec 3 →ₗ[ℝ] ℝ := (11/2 : ℝ) • LinearMap.proj 2
  refine ⟨_, l, 11/2, (Zono.compact generators).image flatten.continuous_of_finiteDimensional,
    (Zono.convex generators).linear_image flatten, ?_, ?_, by norm_num, rfl⟩
  · norm_num [l, Five.w]
  · rintro _ ⟨x, _, rfl⟩
    change 11/2 * (x 2 - 11/2*x 2 * (2/11)) = 0
    ring

theorem image_oblique {P : Matrix (Fin 2) (Fin 3) ℝ} (hP : Projection Five.w P) :
    P.mulVec '' oblique = P.mulVec '' V := by
  have hf (x : Vec 3) (t : ℝ) : P *ᵥ (flatten x + t • Five.w) = P *ᵥ x := by
    change P.mulVecLin ((x - (11/2*x 2) • Five.w) + t • Five.w) = P.mulVecLin x
    rw [map_add, map_sub, map_smul, map_smul, show P.mulVecLin Five.w = 0 from hP.1]
    simp
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨x,hx,rfl⟩, t, _, rfl⟩, rfl⟩
    exact ⟨x,hx,(hf x t).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,0,by norm_num,rfl⟩,hf x 0⟩

theorem mem_oblique {y : Vec 3} :
    y ∈ oblique ↔ ∃ a : Coeff, a.Valid (11/2) ∧
      y = flatten ![a.u + a.d/2, a.v + 5*a.d/2, a.z] + a.t • Five.w := by
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, t, ht, rfl⟩
    obtain ⟨u,v,d,z,hu,hv,hd,hz,rfl⟩ := mem_V.mp hx
    exact ⟨⟨u,v,d,z,t⟩,⟨hu,hv,hd,hz,ht⟩,rfl⟩
  · rintro ⟨a, ⟨hu,hv,hd,hz,ht⟩, rfl⟩
    exact ⟨_,⟨_,mem_V.mpr ⟨_,_,_,_,hu,hv,hd,hz,rfl⟩,rfl⟩,_,ht,rfl⟩

theorem shear_image : shear '' K 0 (11/2) = oblique := by
  ext y
  rw [mem_oblique]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨u,v,d,z,t⟩,⟨hu,hv,hd,⟨hz,hz'⟩,⟨ht,ht'⟩⟩,rfl⟩ := mem_K.mp hx
    refine ⟨⟨u,v,d,-2*t/11,11*z/2⟩,⟨hu,hv,hd,?_,?_⟩,?_⟩
    · constructor <;> dsimp only at * <;> linarith
    · constructor <;> dsimp only at * <;> linarith
    · ext i
      fin_cases i <;> norm_num [shear, flatten, Coeff.pt, Five.w, Five.k, dir] <;> ring
  · rintro ⟨⟨u,v,d,z,t⟩,⟨hu,hv,hd,⟨hz,hz'⟩,⟨ht,ht'⟩⟩,rfl⟩
    refine ⟨_,mem_K.mpr ⟨⟨u,v,d,2*t/11,-11*z/2⟩,⟨hu,hv,hd,?_,?_⟩,rfl⟩,?_⟩
    · constructor <;> dsimp only at * <;> linarith
    · constructor <;> dsimp only at * <;> linarith
    · ext i
      fin_cases i <;> norm_num [shear, flatten, Coeff.pt, Five.w, Five.k, dir] <;> ring

theorem quotient_horizontal {P : Matrix (Fin 2) (Fin 3) ℝ} (hP : Projection Five.w P) :
    iso (P.mulVec '' V) = iso (K 0 (11/2)) := by
  rw [← image_oblique hP, ← Zono.iso_prism oblique_prism hP, ← shear_image]
  exact Zono.iso_linear shear (Zono.compact_segment (Zono.compact generators) _ _)

end Stationary.FiveBody
