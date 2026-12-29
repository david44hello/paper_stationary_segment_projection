-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.Definitions
public import Stationary.Normalize
public import Stationary.Ray
public import Stationary.FiveBodyMoment
public import Stationary.FiveBodyQuotient

@[expose] public section
noncomputable section

open Set Segments Matrix MeasureTheory Filter Topology
namespace Stationary.FiveBody

/-!
# The five-generator example of Section 7

The coefficient and tile lemmas integrate the actual zonotope. The ray
limit identifies the quotient with the endpoint of the same polynomial
in `Stationary.Five`. The shear in `Stationary.FiveBodyQuotient` gives
an independent geometric identification with a horizontal extension.
-/

theorem w_ne : Five.w ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  norm_num [Five.w] at h₀

theorem exists_projection : ∃ P : Matrix (Fin 2) (Fin 3) ℝ, Projection Five.w P := by
  obtain ⟨s,e,_,he,h⟩ := Zono.unit w_ne
  obtain ⟨P,hP⟩ := Zono.projection (h := 2) he
  exact ⟨P, by rw [h, mulVec_smul, hP.1, smul_zero], hP.2⟩

theorem cube_subset : cube 3 ⊆ V := by
  intro x hx
  have h := Zono.mem_cube.mp hx
  refine mem_V.mpr ⟨x 0, x 1, 0, x 2, h 0, h 1, by norm_num, h 2, ?_⟩
  ext i
  fin_cases i <;> simp

theorem body_V : Body V :=
  ⟨Zono.compact generators, Zono.convex generators, Zono.symm generators,
    ⟨0, mem_interior_iff_mem_nhds.mpr (mem_of_superset (Zono.cube_nhds 3) cube_subset)⟩⟩

theorem volume_V : volume.real V = Five.vol 0 := by
  simpa only [Ray.addSegment_zero] using volume_w (b := 0) le_rfl

/-- The varying generator is stored first so that deletion is at index zero. -/
def columns (b : ℝ) : Fin 5 → Vec 3 :=
  Fin.cons (α := fun _ => Vec 3) (b • Five.w) generators

theorem zonotope_columns {b : ℝ} (hb : 0 ≤ b) :
    zonotope (columns b) = addSegment V Five.w b := by
  rw [Zono.split _ 0]
  have hg : columns b ∘ (0 : Fin 5).succAbove = generators := by
    funext i
    simp [columns]
  rw [hg]
  change addSegment V (b • Five.w) 1 = _
  rcases hb.eq_or_lt with h | h
  · subst b
    rw [Ray.addSegment_zero, zero_smul]
    ext x
    simp [addSegment]
    exact fun _ => ⟨0,by norm_num⟩
  · exact Zono.scale _ _ h

theorem volume_columns {b : ℝ} (hb : 0 ≤ b) :
    volume.real (zonotope (columns b)) = Five.vol b := by
  rw [zonotope_columns hb, volume_w hb]

theorem cov_columns {b : ℝ} (hb : 0 ≤ b) :
    cov (zonotope (columns b)) = (1/3 : ℝ) • Five.threeCov b := by
  rw [zonotope_columns hb, cov_w hb]

variable {P : Matrix (Fin 2) (Fin 3) ℝ} (hP : Projection Five.w P)

def family : Family 2 :=
  ⟨V, Five.w, P, body_V.compact, body_V.convex, body_V.symm, w_ne, hP⟩

theorem value {b : ℝ} (hb : 0 ≤ b) :
    (family hP).value b = Five.lengthValue b := iso_w hb

theorem quotient : iso (family hP).B = Five.J 1 := by
  refine tendsto_nhds_unique (Ray.tendsto_value_atTop (family hP) body_V)
    (Five.tendsto_lengthValue.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  exact (value hP hb).symm

theorem iso_columns {b : ℝ} (hb : 0 ≤ b) :
    iso (zonotope (columns b)) = Five.J (Five.param b) := by
  rw [zonotope_columns hb, iso_w hb, Five.lengthValue_eq_J hb]

include hP in
theorem quotient_columns {b : ℝ} (hb : 0 ≤ b) :
    iso (P.mulVec '' zonotope (columns b)) = Five.J 1 := by
  rw [zonotope_columns hb]
  change iso ((family hP).P.mulVec '' (family hP).K b) = _
  rw [(family hP).project_K hb, quotient hP]

theorem fraction {b : ℝ} (hb : 0 ≤ b) :
    (family hP).fraction b = Five.vol 0 / Five.vol b := by
  change volume.real V / volume.real (addSegment V Five.w b) = _
  rw [volume_V, volume_w hb]

theorem regular {b : ℝ} (hb : 0 < b) : (family hP).regular b :=
  ⟨hb, body_V.full.mono (interior_mono (Ray.subset_addSegment V Five.w hb.le))⟩

/-- The same length gives a strict global maximum, strict reversal with
a quantitative gap, and the claimed deletion fraction. -/
theorem exists_strong :
    ∃ b : ℝ, (family hP).strong b ∧ (family hP).fraction b < 0.976 ∧
      25 / 100000 < (family hP).value b - (family hP).value 0 ∧
      26 / 100000 < (family hP).value b - iso (family hP).B := by
  obtain ⟨b,hb,_,hd,hm,h₀,h₁,hf⟩ := Five.exists_strict_length_max
  have hstat : (family hP).stationary b := by
    refine ⟨regular hP hb, hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hb] with t ht
    exact value hP ht.le
  have hmax : (family hP).strictMaximum b := by
    refine ⟨hstat, fun t ht hne => ?_⟩
    rw [value hP ht, value hP hb.le]
    exact hm _ ht hne
  have hlt : iso (family hP).B < (family hP).value b := by
    rw [quotient hP, value hP hb.le]
    linarith
  have hnp : ¬ Prism ((family hP).K b) (family hP).w :=
    fun hp => hlt.ne' ((family hP).prism_eq hb.le hp)
  refine ⟨b,⟨⟨hstat,hnp,hlt.le⟩,hmax,hlt⟩,?_,?_,?_⟩
  · rw [fraction hP hb.le]
    linarith
  · rw [value hP hb.le, value hP le_rfl]
    exact h₀
  · rw [value hP hb.le, quotient hP]
    exact h₁

theorem fiveExample : Stationary.FiveExample := by
  obtain ⟨P,hP⟩ := exists_projection
  obtain ⟨b,hs,hf,_⟩ := exists_strong hP
  exact ⟨family hP,b,⟨generators,rfl⟩,body_V,hs,hf⟩

end Stationary.FiveBody
