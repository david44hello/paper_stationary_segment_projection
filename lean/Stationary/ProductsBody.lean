-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.ProductsBodyInduct
public import Stationary.Normalize
public import Stationary.Ray

@[expose] public section

/-!
# Realization of the product examples of Section 7

Each interval is prepended as coordinate zero. The horizontal speed in the
planar block gives it volume growth rate one, the same as each interval.
Consequently the total growth rate is `m+1` with `m` interval factors.

* `Pencil.cylinder` computes all raw second moments by pairing horizontal
  slices for lengths up to one and then using the midpoint identity.
* `plane_pencil` constructs the two-dimensional seed by the same calculation.
* `buildProduct` iterates the cylinder construction and tracks both the
  generator count and the determinant and adjugate polynomials.
* `product_family` identifies the value on the full length ray and its endpoint.
* `productExamples` proves the sequence statement in `Stationary.Definitions`.
-/

noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {ε b : ℝ} {m : ℕ}

/-- Orthonormal coordinates may be chosen after the moment computation. -/
theorem Realized.family (R : Realized m ε) :
    ∃ F : Family (m+1), F.V = R.V ∧ F.w = R.w := by
  obtain ⟨c,u,hc,hu,hw⟩ := Zono.unit R.w_ne
  obtain ⟨P,hP⟩ := Zono.projection hu
  have hv := R.pencil.body
  have hp : Projection R.w P := by
    refine ⟨?_,hP.2⟩
    rw [hw, Matrix.mulVec_smul, hP.1, smul_zero]
  exact ⟨⟨R.V,R.w,P,hv.compact,hv.convex,hv.symm,R.w_ne,hp⟩,rfl,rfl⟩

theorem family_strong {h : ℕ} (F : Family h) (hv : Body F.V) (hb : 0 < b)
    (hd : HasDerivAt F.value 0 b)
    (hs : ∀ t : ℝ, 0 ≤ t → t ≠ b → F.value t < F.value b)
    (hg : iso F.B < F.value b) : F.strong b := by
  have hi : F.V ⊆ F.K b :=
    fun x hx => ⟨x,hx,0,⟨neg_nonpos.mpr hb.le,hb.le⟩,by simp⟩
  have ht : F.stationary b := ⟨⟨hb,hv.full.mono (interior_mono hi)⟩,hd⟩
  exact ⟨⟨ht,fun hp => hg.ne' (F.prism_eq hb.le hp),hg.le⟩,⟨ht,hs⟩,hg⟩

/-- Full product formula including the endpoint. -/
theorem product_family (he : 0 < ε) (hm : 1 ≤ m) :
    ∃ F : Family (m+1), F.generatedBy (m+3) ∧ Body F.V ∧
      (∀ t : ℝ, 0 ≤ t → F.value t = invariant m ε (fraction (m+1 : ℝ) t)) ∧
      iso F.B = invariant m ε 1 := by
  let R := buildProduct he m
  obtain ⟨F,hv,hw⟩ := R.family
  have hbody : Body F.V := hv.symm ▸ R.pencil.body
  have hg (t : ℝ) (ht : 0 ≤ t) :
      F.value t = invariant m ε (fraction (m+1 : ℝ) t) := by
    rw [Family.value, Family.K, hv, hw]
    exact R.value hm ht
  refine ⟨F,?_,hbody,hg,invariant_quotient (by positivity) hg (Ray.tendsto_value_atTop F hbody)⟩
  unfold Family.generatedBy
  rw [hv]
  exact R.gen

/-- Theorem 1.2, lower-bound examples. -/
theorem productExamples : ProductExamples := by
  unfold ProductExamples
  apply product_examples (S := fun h I R =>
    ∃ (F : Family h) (b : ℝ), F.generatedBy (h+2) ∧ Body F.V ∧ F.strong b ∧
      I = F.value b ∧ R = F.ratio b)
  filter_upwards [eventually_ge_atTop 1] with m hm he _
  obtain ⟨F,hG,hV,hval,_⟩ := product_family he hm
  refine ⟨(m+1 : ℝ),iso F.B,F.value,by positivity,hval,Ray.tendsto_value_atTop F hV,?_⟩
  intro b hb hd hs hg
  exact ⟨F,b,hG,hV,family_strong F hV hb hd hs hg,rfl,rfl⟩

end Stationary.Products
