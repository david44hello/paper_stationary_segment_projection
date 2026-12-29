-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.OneCubeLinear

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace One

open Submodule

theorem classify {h m : ℕ} (hm : m ≤ h+1) (F : Family h) (hg : F.generatedBy m)
    (hr : ∃ b, F.regular b) : Parallelepiped F.V ∨ ∀ t > 0, Prism (F.K t) F.w := by
  obtain ⟨a, ha⟩ := hg
  let L := (Zono.matrix a).mulVecLin
  let S := LinearMap.range L
  have hv : F.V ⊆ S := by
    rw [ha, Zono.image_cube]
    exact image_subset_range _ _
  by_cases hw : F.w ∈ S
  · left
    obtain ⟨b, hb⟩ := hr
    have hsub : F.K b ⊆ S := by
      rintro _ ⟨v,hv',t,_,rfl⟩
      exact S.add_mem (hv hv') (S.smul_mem t hw)
    have htop : S = ⊤ := S.eq_top_of_nonempty_interior' (hb.2.mono (interior_mono hsub))
    have hon : Function.Surjective L := LinearMap.range_eq_top.mp htop
    have hdim : h+1 ≤ m := by simpa using LinearMap.finrank_le_finrank_of_surjective hon
    have he : m = h+1 := le_antisymm hm hdim
    subst m
    refine ⟨LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hon, hon⟩,?_⟩
    rw [ha, Zono.image_cube]
    rfl
  · right
    have hn : S.mkQ F.w ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact hw
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
    intro t ht
    refine ⟨F.V, f.comp S.mkQ, t, F.compact, F.convex, hf, ?_, ht, rfl⟩
    intro x hx
    have hq : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hv hx)
    rw [LinearMap.comp_apply, hq, map_zero]

/-- Proposition 6.1, with the varied generator removed from the count m. -/
theorem oneExtra : OneExtra := by
  intro h m hm F hg hr
  rcases classify hm F hg hr with hV | hp
  · exact oneExtra_of_parallelepiped F hV
  exact Or.inl hp

end One

end Stationary
