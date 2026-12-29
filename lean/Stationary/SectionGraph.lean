-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.AmplifyDefs
public import Segments.GammaIntegral

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof

variable {h : ℕ} {B : ℝ → Set (Vec h)} {J : Set ℝ}

/-- Interpolation on an open interval. -/
structure Sections (B : ℝ → Set (Vec h)) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  convex : Convex ℝ J
  body : ∀ t ∈ J, Body (B t)
  interp : Interpolates B J

namespace Sections
variable (s : Sections B J) {t : ℝ}
include s

theorem zero (ht : t ∈ J) : (0 : Vec h) ∈ B t :=
  mem_of_mem_nhds (GammaDilation.origin (s.body t ht))

theorem radius (ht : t ∈ J) : ∃ r : ℝ, 0 < r ∧ Icc (t-r) (t+r) ⊆ J :=
  Metric.mem_nhds_iff.mp (s.isOpen.mem_nhds ht) |>.elim fun r hr =>
    ⟨r/2,half_pos hr.1,fun y hy => hr.2 (by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hy.1,hy.2])⟩

theorem outer {r : ℝ} (hr : 0 < r) (hJ : Icc (t-r) (t+r) ⊆ J)
    {y : ℝ} (hy : y ∈ J) {x : Vec h} (hx : x ∈ B y) :
    (r / (r + |y-t|)) • x ∈ B t := by
  let d := |y-t|
  have hd : 0 ≤ d := abs_nonneg _
  have hp := add_pos_of_pos_of_nonneg hr hd
  have aux (z : ℝ) (hz : z ∈ Icc (t-r) (t+r)) (he : r*y + d*z = (r+d)*t) :
      (r / (r + d)) • x ∈ B t := by
    have hsum : r/(r+d) + d/(r+d) = 1 := by rw [← add_div,div_self hp.ne']
    have hw : r/(r+d)*y + d/(r+d)*z = t := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,he,mul_div_cancel_left₀ _ hp.ne']
    simpa only [hw,smul_zero,add_zero] using s.interp y hy z (hJ hz) x hx 0
      (s.zero (hJ hz)) _ _ (div_nonneg hr.le hp.le) (div_nonneg hd hp.le) hsum
  by_cases hy' : t ≤ y
  · apply aux (t-r) ⟨le_rfl,by linarith⟩
    rw [show d = y-t from abs_of_nonneg (sub_nonneg.mpr hy')]
    ring
  · apply aux (t+r) ⟨by linarith,le_rfl⟩
    rw [show d = -(y-t) from abs_of_neg (sub_neg.mpr (not_le.mp hy'))]
    ring

theorem inner {r : ℝ} (hr : 0 < r) (hJ : Icc (t-r) (t+r) ⊆ J)
    {y : ℝ} (hy : |y-t| < r) {x : Vec h} (hx : x ∈ B t) :
    (1 - |y-t|/r) • x ∈ B y := by
  have ht : t ∈ J := hJ ⟨by linarith,by linarith⟩
  have aux (z : ℝ) (hz : z ∈ Icc (t-r) (t+r))
      (he : (1 - |y-t|/r)*t + |y-t|/r*z = y) : (1 - |y-t|/r) • x ∈ B y := by
    simpa only [he,smul_zero,add_zero] using s.interp t ht z (hJ hz) x hx 0
      (s.zero (hJ hz)) (1 - |y-t|/r) (|y-t|/r)
      (sub_nonneg.mpr (div_le_one hr |>.mpr hy.le)) (by positivity) (by ring)
  by_cases hy' : t ≤ y
  · apply aux (t+r) ⟨by linarith,le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hy')]
    field_simp
    ring
  · apply aux (t-r) ⟨le_rfl,by linarith⟩
    rw [abs_of_neg (sub_neg.mpr (not_le.mp hy'))]
    field_simp
    ring

theorem graph_closed {I : Set ℝ} (hc : IsClosed I) (hj : I ⊆ J) :
    IsClosed (Amplify.graph B I) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  let l := 𝓝[Amplify.graph B I] z
  have hmem : ∀ᶠ w in l, w ∈ Amplify.graph B I := self_mem_nhdsWithin
  have ht := hc.mem_of_tendsto (continuous_fst.continuousAt.tendsto.mono_left
    (show l ≤ 𝓝 z from nhdsWithin_le_nhds)) (hmem.mono fun _ hw => hw.1)
  obtain ⟨r,hr,hJ⟩ := s.radius (hj ht)
  have hlim : Tendsto (fun w : ℝ × Vec h => (r / (r + |w.1-z.1|)) • w.2) l (𝓝 z.2) := by
    have h : ContinuousAt (fun w : ℝ × Vec h => (r / (r + |w.1-z.1|)) • w.2) z := by
      fun_prop (disch := positivity)
    simpa [hr.ne'] using (h.tendsto.mono_left (show l ≤ 𝓝 z from nhdsWithin_le_nhds))
  exact ⟨ht,(s.body _ (hj ht)).compact.isClosed.mem_of_tendsto hlim
    (hmem.mono fun w hw => s.outer hr hJ (hj hw.1) hw.2)⟩

theorem graph_compact {r : ℝ} (hr : 0 < r) (hJ : Icc (t-r) (t+r) ⊆ J) :
    IsCompact (Amplify.graph B (Icc (t-r) (t+r))) := by
  have ht : t ∈ J := hJ ⟨by linarith,by linarith⟩
  have hk := (s.body _ ht).compact.image (f := fun x : Vec h => (2:ℝ) • x) (by fun_prop)
  apply (isCompact_Icc.prod hk).of_isClosed_subset (s.graph_closed isClosed_Icc hJ)
  rintro ⟨y,x⟩ ⟨hy,hx⟩
  have hy' : 2*t-y ∈ Icc (t-r) (t+r) := ⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩
  have hmid := s.interp y (hJ hy) _ (hJ hy') x hx 0 (s.zero (hJ hy'))
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_zero,add_zero,show 1/2*y+1/2*(2*t-y) = t by ring] at hmid
  exact ⟨hy,_,hmid,by simp [smul_smul]⟩

end Sections
end DriftProof

end Stationary
