-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.WeightedMoments
public import Stationary.Cost

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
open Segments.Chord.Forward Segments.Chord.Stats
namespace Stationary.Weight

variable {h : ℕ} {Q B : Set (Vec h)}

/-- Normalized survival for a family of nested bodies. -/
def survival (Q : Set (Vec h)) (A : ℝ → Set (Vec h)) (t : ℝ) :=
  volume.real (A t) / volume.real Q

/-- Geometric data of the superlevel family on the half-open interval. -/
structure Sections (Q : Set (Vec h)) (A : ℝ → Set (Vec h)) (M : ℝ) : Prop where
  pos : 0 < M
  base : A 0 = Q
  body : ∀ t ∈ Ico 0 M, Body (A t)
  nested : AntitoneOn A (Ico 0 M)
  interp : Interpolates A (Ioo 0 M)

variable {A : ℝ → Set (Vec h)} {M t L b : ℝ}

theorem Sections.bodyQ (s : Sections Q A M) : Body Q :=
  s.base ▸ s.body 0 (left_mem_Ico.mpr s.pos)

theorem Sections.sub (s : Sections Q A M) (ht : t ∈ Ico 0 M) : A t ⊆ Q :=
  s.base ▸ s.nested (left_mem_Ico.mpr s.pos) ht ht.1

theorem Sections.survival_pos (s : Sections Q A M) (ht : t ∈ Ico 0 M) :
    0 < survival Q A t :=
  div_pos (s.body t ht).vol_pos s.bodyQ.vol_pos

theorem Sections.survival_zero (s : Sections Q A M) : survival Q A 0 = 1 := by
  rw [survival, s.base, div_self s.bodyQ.vol_pos.ne']

theorem Sections.anti (s : Sections Q A M) : AntitoneOn (survival Q A) (Ico 0 M) := by
  intro u hu v hv huv
  exact div_le_div_of_nonneg_right
    (measureReal_mono (s.nested hu hv huv) (s.body u hu).compact.measure_lt_top.ne) s.bodyQ.vol_pos.le

/-- Constant families in the drift theorem give a variance inequality
at every section, including exceptional parameter values. -/
theorem static_drift (drift : Drift) (hh : 1 ≤ h) (hB : Body B) :
    variance B normSq + 4 * (cov B).trace ^ 2 / h ≤ 5.49 * (cov B * cov B).trace := by
  have hs : Interpolates (fun _ => B) univ :=
    fun _ _ _ _ _ hx _ hy _ _ ha hb hab => hB.convex hx hy ha hb hab
  have he : Expansion (fun _ : ℝ => Real.log (volume.real B)) 0 0 0 := by
    simp [Expansion]
  have hd : ∀ i j, HasDerivAt (fun _ : ℝ => cov B i j) ((0 : Mat h) i j) 0 :=
    fun i j => hasDerivAt_const _ _
  have hb := drift hh (fun _ => B) univ isOpen_univ convex_univ
    (fun _ _ => hB) hs 0 (mem_univ _) 0 0 0 he hd 1 Matrix.isSymm_one
  have hq : quad (1 : Mat h) = normSq := by ext x; simp [quad, normSq]
  simpa [hq] using hb.2.2

theorem radial_range (drift : Drift) (var : Inputs.QuadraticVariance)
    (hh : 1 ≤ h) (hQ : Body Q) (hi : cov Q = 1)
    (hB : Body B) (hsub : B ⊆ Q) (hL : 0 ≤ L)
    (hw : Real.exp (-L) ≤ volume.real B / volume.real Q)
    (hb : b ^ 2 = scaleSq h L) :
    variance B (radial b) ∈ Ioo 0 1 := by
  have hb' : 0 < b ^ 2 := hb.symm ▸ scaleSq_pos (by positivity) L
  rw [variance_radial hB]
  refine ⟨div_pos (variance_normSq_pos hh hB) hb', (div_lt_one hb').mpr ?_⟩
  linarith only [static_drift drift hh hB, trace_budget var hh hQ hi hB hsub hL hw, hb]

/-- Normalize the derivative of the trace by the same fixed scale as
the radial variable. -/
theorem mean_deriv (s : Sections Q A M) (ht : t ∈ Ioo 0 M)
    {C : Mat h} (hd : ∀ i j, HasDerivAt (fun u => cov (A u) i j) (C i j) t) (b : ℝ) :
    HasDerivAt (fun u => avg (A u) (radial b)) (C.trace / b) t := by
  have htr : HasDerivAt (fun u => (cov (A u)).trace) C.trace t := by
    change HasDerivAt (fun u => ∑ i, cov (A u) i i) (∑ i, C i i) t
    exact HasDerivAt.fun_sum fun i _ => hd i i
  apply ((htr.sub_const (h : ℝ)).div_const b).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using mean_radial
    (s.body u (Ioo_subset_Ico_self hu)) b

theorem scalar_drift {V D k q b : ℝ}
    (hb : 0 < b) (hk : 0 ≤ k) (hkq : k ≤ q) (hz : k = 0 → D = 0)
    (hv : V + D ^ 2 / k ≤ b ^ 2 - 1) :
    (D / b) ^ 2 ≤ (1 - V / b ^ 2) * q := by
  have hV : 0 ≤ b ^ 2 - V := by
    linarith only [hv, div_nonneg (sq_nonneg D) hk]
  have hD : D ^ 2 ≤ (b ^ 2 - V) * k := by
    rcases hk.eq_or_lt with h | h
    · rw [hz h.symm, ← h]; simp
    · exact (div_le_iff₀ h).mp (by linarith only [hv])
  have hD' := hD.trans (mul_le_mul_of_nonneg_left hkq hV)
  rw [div_pow, show (1 - V / b ^ 2) * q = (b ^ 2 - V) * q / b ^ 2 by field_simp]
  exact div_le_div_of_nonneg_right hD' (sq_nonneg _)

def correction (A : ℝ → Set (Vec h)) (p : ℝ → ℝ) (b t : ℝ) :=
  2 * p t * (cov (A t)).trace / (h * b)

/-- Identity test in the original coordinates. Includes the zero denominator
case in the drift inequality. -/
theorem moment_one (drift : Drift) (var : Inputs.QuadraticVariance) (hh : 1 ≤ h)
    (s : Sections Q A M) (hi : cov Q = 1) (ht : t ∈ Ioo 0 M)
    (hL : 0 ≤ L) (hw : Real.exp (-L) ≤ survival Q A t)
    (hb : 0 < b) (hb₂ : b ^ 2 = scaleSq h L)
    {p : ℝ → ℝ} (he : Expansion (fun u => Real.log (volume.real (A u))) t (-p t) (-deriv p t))
    {C : Mat h} (hd : ∀ i j, HasDerivAt (fun u => cov (A u) i j) (C i j) t) :
    (deriv (fun u => avg (A u) (radial b)) t + correction A p b t) ^ 2 ≤
      (1 - variance (A t) (radial b)) * deriv p t := by
  have ht' := Ioo_subset_Ico_self ht
  have hB := s.body t ht'
  have hq : quad (1 : Mat h) = normSq := by ext x; simp [quad, normSq]
  have hdft := drift hh A (Ioo 0 M) isOpen_Ioo (convex_Ioo _ _)
    (fun u hu => s.body u (Ioo_subset_Ico_self hu)) s.interp t ht _ _ C he hd 1 Matrix.isSymm_one
  simp only [Matrix.one_mul, hq, neg_neg, neg_sq] at hdft
  have htr := trace_budget var hh s.bodyQ hi hB (s.sub ht') hL hw
  have hn : 0 < (h : ℝ) := by exact_mod_cast hh
  rw [(mean_deriv s ht hd b).deriv, variance_radial hB, correction,
    show C.trace / b + 2 * p t * (cov (A t)).trace / (h * b) =
      (C.trace - 2 * -p t * (cov (A t)).trace / h) / b by field_simp; ring]
  apply scalar_drift hb hdft.1 (sub_le_self _ (by positivity)) hdft.2.1
  linarith only [hdft.2.2, htr, hb₂]

end Stationary.Weight

