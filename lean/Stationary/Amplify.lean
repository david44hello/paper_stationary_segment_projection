-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyAverage

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

variable {D : ℝ → Set (Vec h)} {I : Set ℝ} {s : ℝ}

/-- Total variance for the sum of the N quadratic forms, before division by N.
All integrations use the original (unwhitened) coordinates. -/
theorem marginal_variance (hN : 1 ≤ N) (hI : IsCompact I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (s : ℝ) (M : Mat h) :
    (∫ x, (quad (diag N M) x)^2 * marginal D I s N x) / (∫ x, marginal D I s N x) -
      ((∫ x, quad (diag N M) x * marginal D I s N x) / (∫ x, marginal D I s N x))^2 =
    (N : ℝ) * (expect D I s N (fun y => variance (D y) (quad M)) +
      (N : ℝ) * (expect D I s N (fun y => (avg (D y) (quad M))^2) -
        (expect D I s N (fun y => avg (D y) (quad M)))^2)) := by
  rw [marginal_quad_sq hN hI hg hb, marginal_quad hI hg hb]
  ring

/-- Finite replication step of Proposition 2.1. The two inputs are the
raw-coordinate form of the published theorem and log-concavity of the
marginal. The other density hypotheses follow from compactness and symmetry. -/
theorem finite (hr : RawVariance) (hh : 1 ≤ h) (hN : 1 ≤ N)
    (hI : IsCompact I) (hvol : 0 < volume I) (hg : IsCompact (graph D I))
    (hb : ∀ y ∈ I, Body (D y)) (hl : MarginalLogConcave D I s N)
    (M : Mat h) (hM : M.IsSymm) : Bound D I s N M := by
  have hd : 1 ≤ N*h := Nat.mul_pos hN hh
  have hv := hr hd (marginal D I s N) (marginal_nonneg D I s)
    (marginal_usc hI hg s N) (marginal_even hb s) hl (marginal_support hI hg s N)
    (mass_pos hI hvol hg hb s N) (diag N (A D I s N)) (marginal_cov hI hg hb s N)
    (diag N M) (diag_symm hM N)
  rw [marginal_variance hN hI hg hb] at hv
  simp only [diag_mul, diag_trace] at hv
  rw [mul_left_comm (5.49 : ℝ) (N : ℝ)] at hv
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact le_of_mul_le_mul_left hv hn

/-- Interval version, directly applicable to the shrinking windows of Section 2. -/
theorem finite_Icc (hr : RawVariance) (hh : 1 ≤ h) (hN : 1 ≤ N) {a b : ℝ} (hab : a < b)
    (hg : IsCompact (graph D (Icc a b))) (hb : ∀ y ∈ Icc a b, Body (D y))
    (hl : MarginalLogConcave D (Icc a b) s N)
    (M : Mat h) (hM : M.IsSymm) : Bound D (Icc a b) s N M :=
  finite hr hh hN isCompact_Icc (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    hg hb hl M hM

end Stationary.Amplify
