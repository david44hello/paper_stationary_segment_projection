-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Segments.Vertical
public import Segments.Geometry

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {n : ℕ} {V : Set (Vec n)} {w : Vec n} {b : ℝ}

/-- The interval coordinate comes first. -/
def up (w : Vec n) : Vec (n+1) := pt w 1

def strip (V : Set (Vec n)) (w : Vec n) (b : ℝ) :=
  addSegment (Zono.cylinder V) (up w) b

theorem cylinder_body (hV : Body V) : Body (Zono.cylinder V) := by
  let E := (Zono.coords n).toContinuousLinearEquiv
  have h : Zono.cylinder V = E ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ V) := rfl
  rw [h]
  refine ⟨E.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod hV.compact),
    ((convex_Icc _ _).prod hV.convex).linear_preimage E.toLinearMap, ?_, ?_⟩
  · intro x
    rw [mem_preimage, mem_preimage, map_neg]
    simp only [mem_prod, Prod.fst_neg, Prod.snd_neg, mem_Icc, ← hV.symm]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩,hy⟩
  · change (interior (E.toHomeomorph ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ V))).Nonempty
    rw [← E.toHomeomorph.preimage_interior, interior_prod_eq, interior_Icc]
    obtain ⟨x,hx⟩ := hV.full
    exact ⟨E.toHomeomorph.symm (0,x), by simp [hx]⟩

theorem mem_strip (V : Set (Vec n)) (w : Vec n) (b z : ℝ) (x : Vec n) :
    pt x z ∈ strip V w b ↔
      ∃ y ∈ V, ∃ t ∈ Icc (-b) b, z-t ∈ Icc (-1 : ℝ) 1 ∧ x = y + t • w := by
  constructor
  · rintro ⟨p, ⟨hp,hp'⟩, t, ht, h⟩
    refine ⟨proj n p, hp', t, ht, ?_, ?_⟩
    · have he := congrFun h 0
      simp [up] at he
      rwa [show z-t = p 0 by linarith]
    · simpa [up] using congrArg (proj n) h
  · rintro ⟨y,hy,t,ht,hu,rfl⟩
    refine ⟨pt y (z-t), ⟨hu, ?_⟩, t, ht, ?_⟩
    · change proj n (pt y (z-t)) ∈ V
      rwa [proj_pt]
    · apply Geometry.ext <;> simp [up]

def slice (V : Set (Vec n)) (w : Vec n) (b : ℝ) (f : Vec (n+1) → ℝ) (z : ℝ) :=
  ∫ x : Vec n, (strip V w b).indicator f (pt x z)

theorem slice_shift (hv : IsCompact V) (w : Vec n) (b : ℝ) (f : Vec (n+1) → ℝ)
    (z c d : ℝ) (he : ∀ t : ℝ, t ∈ Icc (-b) b ∧ z-t ∈ Icc (-1 : ℝ) 1 ↔
      t-c ∈ Icc (-d) d) :
    slice V w b f z = ∫ x in addSegment V w d, f (pt (x + c • w) z) := by
  have hx (x : Vec n) : pt (x + c • w) z ∈ strip V w b ↔ x ∈ addSegment V w d := by
    rw [mem_strip]
    constructor
    · rintro ⟨y,hy,t,ht,ht',h⟩
      refine ⟨y,hy,t-c,(he t).mp ⟨ht,ht'⟩,?_⟩
      rw [sub_smul, ← add_sub_assoc, ← h, add_sub_cancel_right]
    · rintro ⟨y,hy,t,ht,rfl⟩
      obtain ⟨h₁,h₂⟩ := (he (t+c)).mpr (by simpa using ht)
      exact ⟨y,hy,t+c,h₁,h₂,by rw [add_smul,add_assoc]⟩
  let E := MeasurableEquiv.addRight (c • w)
  have hp : MeasurePreserving E volume volume := measurePreserving_add_right volume _
  unfold slice
  rw [← hp.integral_comp' (fun x => (strip V w b).indicator f (pt x z)),
    ← integral_indicator (Zono.compact_segment hv w d).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  change (strip V w b).indicator f (pt (x + c • w) z) = _
  by_cases h : x ∈ addSegment V w d
  · rw [indicator_of_mem ((hx x).mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt (hx x).mp h), indicator_of_notMem h]

theorem slice_fubini (hv : Body V) (w : Vec n) (hb : 0 ≤ b)
    {f : Vec (n+1) → ℝ} (hf : Continuous f) :
    Integrable (slice V w b f) ∧
      (∫ p in strip V w b, f p) = ∫ z in -(1+b)..(1+b), slice V w b f z := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving E ((volume : Measure ℝ).prod (volume : Measure (Vec n)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have heq (z : ℝ) (x : Vec n) : E (z,x) = pt x z := by
    simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, pt]
  have hc : IsCompact (strip V w b) := Zono.compact_segment (cylinder_body hv).compact _ _
  let g := (strip V w b).indicator f
  have hg : Integrable g := (integrable_indicator_iff hc.measurableSet).mpr
    (hf.continuousOn.integrableOn_compact hc)
  have hge := (he.integrable_comp_emb E.measurableEmbedding).mpr hg
  have hsl : (fun z => ∫ x, g (E (z,x))) = slice V w b f := by
    simp only [heq, g]
    rfl
  constructor
  · rw [← hsl]; exact hge.integral_prod_left
  rw [← integral_indicator hc.measurableSet, ← he.integral_comp' g,
    integral_prod (fun p => g (E p)) hge, hsl, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Icc (-(1+b)) (1+b)
  · exact (indicator_of_mem hz _).symm
  rw [indicator_of_notMem hz]
  unfold slice
  have hn (x : Vec n) : pt x z ∉ strip V w b := by
    rw [mem_strip]
    rintro ⟨y,hy,t,⟨ht,ht'⟩,⟨hu,hu'⟩,_⟩
    exact hz ⟨by linarith,by linarith⟩
  simp [hn]


def pair (V : Set (Vec n)) (w : Vec n) (f : Vec (n+1) → ℝ) (z c d : ℝ) : ℝ :=
  ∫ x in addSegment V w d, f (pt (x + c • w) z) + f (pt (x + (-c) • w) (-z))

theorem slice_pair (hv : IsCompact V) (w : Vec n) (b : ℝ)
    {f : Vec (n+1) → ℝ} (hf : Continuous f)
    (z c d : ℝ) (he : ∀ t : ℝ, t ∈ Icc (-b) b ∧ z-t ∈ Icc (-1 : ℝ) 1 ↔
      t-c ∈ Icc (-d) d) :
    slice V w b f z + slice V w b f (-z) = pair V w f z c d := by
  have he' : ∀ t : ℝ, t ∈ Icc (-b) b ∧ -z-t ∈ Icc (-1 : ℝ) 1 ↔
      t-(-c) ∈ Icc (-d) d := by
    intro t
    have hh := he (-t)
    simp only [mem_Icc] at hh ⊢
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      obtain ⟨u,v⟩ := hh.mp ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      constructor <;> linarith
    · rintro ⟨u,v⟩
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hh.mpr ⟨by linarith,by linarith⟩
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hi (a t : ℝ) : IntegrableOn (fun x => f (pt (x + a • w) t))
      (addSegment V w d) volume := by
    apply ContinuousOn.integrableOn_compact (Zono.compact_segment hv w d)
    apply Continuous.continuousOn
    apply hf.comp
    apply continuous_pi
    intro i
    cases i using Fin.cases <;> simp [pt] <;> fun_prop
  rw [slice_shift hv w b f z c d he, slice_shift hv w b f (-z) (-c) d he', pair,
    integral_add (hi _ _) (hi _ _)]

theorem integral_pair (hv : Body V) (w : Vec n) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {f : Vec (n+1) → ℝ} (hf : Continuous f) :
    (∫ p in strip V w b, f p) =
      (∫ z in (0 : ℝ)..(1-b), pair V w f z 0 b) +
      ∫ z in (1-b)..(1+b), pair V w f z ((b+z-1)/2) ((1+b-z)/2) := by
  obtain ⟨hi,he⟩ := slice_fubini hv w hb hf
  have hn : Integrable (fun z => slice V w b f (-z)) := by
    exact hi.comp_neg
  have h (a c : ℝ) : IntervalIntegrable (fun z => slice V w b f z + slice V w b f (-z))
      volume a c := (hi.add hn).intervalIntegrable
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := 1+b) (slice V w b f)
  rw [neg_zero] at hneg
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (b := 0)) hi.intervalIntegrable, add_comm, ← hneg, ← intervalIntegral.integral_add
    hi.intervalIntegrable hn.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals (h 0 (1-b)) (h _ _)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith)]
    intro z hz
    apply slice_pair hv.compact w b hf
    intro t
    simp only [mem_Icc, sub_zero, and_iff_left_iff_imp]
    exact fun ht => ⟨by linarith [ht.2,hz.1],by linarith [ht.1,hz.2]⟩
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith)]
    intro z hz
    apply slice_pair hv.compact w b hf
    intro t
    simp only [mem_Icc]
    constructor
    · rintro ⟨⟨_,ht⟩,_,hu⟩
      constructor <;> linarith
    · rintro ⟨ht,hu⟩
      exact ⟨⟨by linarith [hz.1],by linarith⟩,by linarith [hz.1],by linarith⟩

end Stationary.Products
