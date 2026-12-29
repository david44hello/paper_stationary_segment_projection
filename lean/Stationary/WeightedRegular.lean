-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedDrift

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
open Segments.Chord.Forward Segments.Chord.Stats
namespace Stationary.Weight

variable {h : ℕ} {Q B : Set (Vec h)}

/-- Nonnegative observables have larger unnormalized integrals on
the larger body. -/
theorem nested_mean (hQ : Body Q) (hB : Body B) (hsub : B ⊆ Q)
    {f : Vec h → ℝ} (hf : Continuous f) (h₀ : ∀ x ∈ Q, 0 ≤ f x) :
    volume.real B / volume.real Q * avg B f ≤ avg Q f := by
  have h₁ := hQ.vol_pos
  have h₂ := hB.vol_pos
  have hi : IntegrableOn f Q := hf.continuousOn.integrableOn_compact hQ.compact
  have hle : (∫ x in B, f x) ≤ ∫ x in Q, f x :=
    setIntegral_mono_set hi ((ae_restrict_mem hQ.compact.measurableSet).mono h₀)
      hsub.eventuallySubset
  unfold avg
  field_simp
  exact hle

theorem nested_mean_sub_le (hQ : Body Q) (hB : Body B) (hsub : B ⊆ Q)
    {f : Vec h → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ x ∈ Q, |f x| ≤ K) :
    |avg B f - avg Q f| ≤ 2 * K * (1 - volume.real B / volume.real Q) := by
  have h₁ := nested_mean hQ hB hsub (f := fun x => K + f x) (continuous_const.add hf)
    (fun x hx => by linarith only [(abs_le.mp (hK x hx)).1])
  have h₂ := nested_mean hQ hB hsub (f := fun x => K - f x) (continuous_const.sub hf)
    (fun x hx => sub_nonneg.mpr (abs_le.mp (hK x hx)).2)
  have hci : IntegrableOn (fun _ : Vec h => K) B := integrableOn_const hB.compact.measure_lt_top.ne
  have hcj : IntegrableOn (fun _ : Vec h => K) Q := integrableOn_const hQ.compact.measure_lt_top.ne
  have hi : IntegrableOn f B := hf.continuousOn.integrableOn_compact hB.compact
  have hj : IntegrableOn f Q := hf.continuousOn.integrableOn_compact hQ.compact
  rw [avg_add hci hi, avg_add hcj hj, avg_const hB, avg_const hQ] at h₁
  rw [avg_sub hci hi, avg_sub hcj hj, avg_const hB, avg_const hQ] at h₂
  have hw := sub_nonneg.mpr ((div_le_one hQ.vol_pos).mpr
    (measureReal_mono hsub hQ.compact.measure_lt_top.ne))
  have hlo := average_nonneg hB (f := fun x => K + f x)
    (fun x hx => by linarith only [(abs_le.mp (hK x (hsub hx))).1])
  have hhi := average_nonneg hB (f := fun x => K - f x)
    (fun x hx => sub_nonneg.mpr (abs_le.mp (hK x (hsub hx))).2)
  rw [avg_add hci hi, avg_const hB] at hlo
  rw [avg_sub hci hi, avg_const hB] at hhi
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, mul_nonneg hw hlo, mul_nonneg hw hhi]

variable {A : ℝ → Set (Vec h)} {M t a b : ℝ}

theorem Sections.ratio (s : Sections Q A M) {u v : ℝ} (hu : u ∈ Ico 0 M) :
    survival Q A v / survival Q A u = volume.real (A v) / volume.real (A u) := by
  have := s.bodyQ.vol_pos
  have := (s.body u hu).vol_pos
  unfold survival
  field_simp

/-- Convexity and monotonicity of the negative log survival give
a uniform bound on all the secants up to any strictly interior level. -/
theorem Sections.log_bound (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (hb : b ∈ Ico 0 M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Icc 0 b, ∀ v ∈ Icc 0 b, u ≤ v →
      1 - survival Q A v / survival Q A u ≤ D * (v - u) := by
  obtain ⟨d, hbd, hd⟩ := exists_between hb.2
  let S := survival Q A
  have hd' : d ∈ Ico 0 M := ⟨hb.1.trans hbd.le, hd⟩
  have hlog (t : ℝ) (ht : t ∈ Ico 0 M) : Real.log (S t) ≤ 0 := by
    apply Real.log_nonpos (s.survival_pos ht).le
    exact (s.anti (left_mem_Ico.mpr s.pos) ht ht.1).trans_eq s.survival_zero
  refine ⟨-Real.log (S d) / (d - b), div_nonneg (neg_nonneg.mpr (hlog d hd'))
    (sub_nonneg.mpr hbd.le), ?_⟩
  intro u hu v hv huv
  have hu' : u ∈ Ico 0 M := ⟨hu.1, hu.2.trans_lt hb.2⟩
  have hv' : v ∈ Ico 0 M := ⟨hv.1, hv.2.trans_lt hb.2⟩
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (s.survival_pos hv') (s.survival_pos hu'))
  rw [Real.log_div (s.survival_pos hv').ne' (s.survival_pos hu').ne'] at h₁
  rcases huv.eq_or_lt with rfl | huv
  · rw [div_self (s.survival_pos hu').ne', sub_self, sub_self, mul_zero]
  have h₂ : (-Real.log (S v) - -Real.log (S u)) / (v - u) ≤
      (-Real.log (S d) - -Real.log (S v)) / (d - v) :=
    hc.neg.slope_mono_adjacent hu' hd' huv (hv.2.trans_lt hbd)
  have h₃ := h₂.trans (div_le_div₀ (neg_nonneg.mpr (hlog d hd'))
    (sub_le_self _ (neg_nonneg.mpr (hlog v hv'))) (sub_pos.mpr hbd)
    (sub_le_sub_left hv.2 d))
  exact (show 1 - S v / S u ≤ -Real.log (S v) - -Real.log (S u) by
    unfold S; linarith only [h₁]).trans ((div_le_iff₀ (sub_pos.mpr huv)).mp h₃)

/-- Local regularity of section moments follows by nesting alone once
the log survival is concave. This also covers the endpoint `0`. -/
theorem Sections.lipschitz_avg (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (hb : b ∈ Ico 0 M) {f : Vec h → ℝ} (hf : Continuous f) :
    ∃ K, LipschitzOnWith K (fun u => avg (A u) f) (Icc 0 b) := by
  obtain ⟨D, hD, hlog⟩ := s.log_bound hc hb
  obtain ⟨K, hK⟩ := s.bodyQ.compact.exists_bound_of_continuousOn hf.continuousOn
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_of_mem_nhds (GammaDilation.origin s.bodyQ)))
  have hle (u : ℝ) (hu : u ∈ Icc 0 b) (v : ℝ) (hv : v ∈ Icc 0 b) (huv : u ≤ v) :
      dist (avg (A v) f) (avg (A u) f) ≤ 2 * K * D * dist v u := by
    have hu' : u ∈ Ico 0 M := ⟨hu.1, hu.2.trans_lt hb.2⟩
    have hv' : v ∈ Ico 0 M := ⟨hv.1, hv.2.trans_lt hb.2⟩
    have h₁ := nested_mean_sub_le (s.body u hu') (s.body v hv') (s.nested hu' hv' huv) hf
      (K := K) (fun x hx => by rw [← Real.norm_eq_abs]; exact hK x (s.sub hu' hx))
    rw [← s.ratio hu'] at h₁
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv), mul_assoc (2 * K)]
    exact h₁.trans (mul_le_mul_of_nonneg_left (hlog u hu v hv huv) (by positivity))
  refine ⟨⟨2 * K * D, by positivity⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro u hu v hv
  rcases le_total v u with h | h
  · exact hle v hv u hu h
  · rw [dist_comm, dist_comm u v]
    exact hle u hu v hv h

theorem Sections.ac_avg (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < M)
    {f : Vec h → ℝ} (hf : Continuous f) :
    AbsolutelyContinuousOnInterval (fun u => avg (A u) f) a b := by
  obtain ⟨_, hl⟩ := s.lipschitz_avg hc ⟨ha.trans hab, hb⟩ hf
  exact (hl.mono (show uIcc a b ⊆ Icc 0 b by
    rw [uIcc_of_le hab]; exact Icc_subset_Icc ha le_rfl)).absolutelyContinuousOnInterval

theorem Sections.ac_variance (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < M)
    {f : Vec h → ℝ} (hf : Continuous f) :
    AbsolutelyContinuousOnInterval (fun u => variance (A u) f) a b := by
  have h₁ := s.ac_avg hc ha hab hb hf
  simp only [variance, sq]
  exact (s.ac_avg hc ha hab hb (hf.mul hf)).sub (h₁.mul h₁)


theorem Sections.ae_avg (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    {f : Vec h → ℝ} (hf : Continuous f) :
    ∀ᵐ t, t ∈ Ioo 0 M → DifferentiableAt ℝ (fun u => avg (A u) f) t := by
  apply ae_of_mem_of_ae_of_mem_inter_Ioo
  intro a b ha hb hab
  filter_upwards [(s.ac_avg hc ha.1.le hab.le hb.2 hf).ae_differentiableAt] with t ht ht'
  exact ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht'.2)

theorem Sections.ae_variance (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    {f : Vec h → ℝ} (hf : Continuous f) :
    ∀ᵐ t, t ∈ Ioo 0 M → DifferentiableAt ℝ (fun u => variance (A u) f) t := by
  apply ae_of_mem_of_ae_of_mem_inter_Ioo
  intro a b ha hb hab
  filter_upwards [(s.ac_variance hc ha.1.le hab.le hb.2 hf).ae_differentiableAt] with t ht ht'
  exact ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht'.2)

theorem Sections.ae_cov (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u))) :
    ∀ᵐ t, t ∈ Ioo 0 M → ∃ C : Mat h, ∀ i j,
      HasDerivAt (fun u => cov (A u) i j) (C i j) t := by
  have hall : ∀ᵐ t, ∀ i j, t ∈ Ioo 0 M →
      DifferentiableAt ℝ (fun u => cov (A u) i j) t :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      s.ae_avg hc (f := fun x => x i * x j) (by fun_prop)
  filter_upwards [hall] with t ht ht'
  exact ⟨Matrix.of fun i j => deriv (fun u => cov (A u) i j) t,
    fun i j => (ht i j ht').hasDerivAt⟩

theorem Sections.continuousOn_avg (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u)))
    {f : Vec h → ℝ} (hf : Continuous f) :
    ContinuousOn (fun u => avg (A u) f) (Ico 0 M) := by
  intro t ht
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨K, hK⟩ := s.lipschitz_avg hc ⟨ht.1.trans htb.le, hb⟩ hf
  apply (hK.continuousOn t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htb)]
    with u hu hu' using ⟨hu.1, le_of_lt hu'⟩

theorem Sections.continuousOn_trace (s : Sections Q A M)
    (hc : ConcaveOn ℝ (Ico 0 M) (fun u => Real.log (survival Q A u))) :
    ContinuousOn (fun u => (cov (A u)).trace) (Ico 0 M) :=
  (s.continuousOn_avg hc cont_normSq).congr
    (fun u hu => (avg_norm (s.body u hu)).symm)

end Stationary.Weight

