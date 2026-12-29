-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Five generators in dimension three

The finite calculation for the last example of Section 7. The starting data are the
planar minor sum and moment matrix and the rank-one covariance formula. The geometry
identifying these data with volume and covariance is separate.
-/

noncomputable section

namespace Stationary.Five

open Matrix Set
open scoped Matrix.Norms.Elementwise

/-! ## The planar block and its directional derivative -/

def x : ℝ := 1 / 2
def y : ℝ := 5 / 2
def k : ℝ := 2 / 3

def U (a c : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![a, 0, c * x; 0, 1, c * y]

def ell (a c : ℝ) : Fin 3 → ℝ := ![c * x, a * c * y, a]

def P (a c : ℝ) : ℝ := ∑ i, ell a c i

def PH (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  U a c * diagonal (fun i => P a c + 2 * ell a c i) * (U a c)ᵀ

theorem ell_eq_abs_minor {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (i : Fin 3) :
    ell a c i = |((U a c).submatrix id i.succAbove).det| := by
  rw [det_fin_two]
  fin_cases i <;>
    norm_num [ell, U, x, y, Fin.succAbove, Fin.lt_def, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hc]
  ring

theorem P_eq (a c : ℝ) : P a c = c * x + a * c * y + a := by
  simp [P, ell, Fin.sum_univ_succ, add_assoc]

theorem PH_eq (a c : ℝ) :
    PH a c =
      !![a ^ 2 * (P a c + 2 * (c * x)) + (c * x) ^ 2 * (P a c + 2 * a),
         (c * x) * (c * y) * (P a c + 2 * a);
         (c * x) * (c * y) * (P a c + 2 * a),
         P a c + 2 * (a * c * y) + (c * y) ^ 2 * (P a c + 2 * a)] := by
  ext i j
  unfold PH
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal, Fin.sum_univ_succ, ell, U] <;> ring

def scaleA (t : ℝ) : ℝ := 1 + t * (1 - k * x / y)
def scaleC (t : ℝ) : ℝ := 1 + t * (k / y)

theorem planar_direction :
    (1 - k * x / y) • ![(1 : ℝ), 0] + (k / y) • ![x, y] = ![1, k] := by
  ext i
  fin_cases i <;> norm_num [k, x, y]

theorem hasDerivAt_scaleA : HasDerivAt scaleA (13 / 15) 0 := by
  unfold scaleA
  convert ((hasDerivAt_id' (0 : ℝ)).mul_const (1 - k * x / y)).const_add 1 using 1
  norm_num [k, x, y]

theorem hasDerivAt_scaleC : HasDerivAt scaleC (4 / 15) 0 := by
  unfold scaleC
  convert ((hasDerivAt_id' (0 : ℝ)).mul_const (k / y)).const_add 1 using 1
  norm_num [k, y]

theorem P_one : P 1 1 = 4 := by norm_num [P_eq, x, y]

theorem PH_one : PH 1 1 = !![13 / 2, 15 / 2; 15 / 2, 93 / 2] := by
  rw [PH_eq, P_one]
  norm_num [x, y]

theorem hasDerivAt_P :
    HasDerivAt (fun t => P (scaleA t) (scaleC t)) (23 / 6) 0 := by
  simp only [P_eq]
  have ha := hasDerivAt_scaleA
  have hc := hasDerivAt_scaleC
  convert ((hc.mul_const x).add ((ha.mul hc).mul_const y)).add ha using 1
  norm_num [scaleA, scaleC, x, y]

theorem hasDerivAt_PH :
    HasDerivAt (fun t => PH (scaleA t) (scaleC t))
      !![359 / 24, 263 / 24; 263 / 24, 1543 / 24] 0 := by
  have ha := hasDerivAt_scaleA
  have hc := hasDerivAt_scaleC
  have hp := hasDerivAt_P
  have hu := hc.mul_const x
  have hv := hc.mul_const y
  have hd₁ := hp.add (hu.const_mul 2)
  have hd₂ := hp.add (((ha.mul hc).mul_const y).const_mul 2)
  have hd₃ := hp.add (ha.const_mul 2)
  have h₀₀ := ((ha.pow 2).mul hd₁).add ((hu.pow 2).mul hd₃)
  have h₀₁ := (hu.mul hv).mul hd₃
  have h₁₁ := hd₂.add ((hv.pow 2).mul hd₃)
  simp only [PH_eq]
  change HasDerivAt (𝕜 := ℝ) (F := Fin 2 → Fin 2 → ℝ) _ _ _
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · convert h₀₀ using 1 <;> first | rfl | norm_num [scaleA, scaleC, P_one, x, y]
  · convert h₀₁ using 1 <;> first | rfl | norm_num [scaleA, scaleC, P_one, x, y]
  · convert h₀₁ using 1 <;> first | rfl | norm_num [scaleA, scaleC, P_one, x, y]
  · convert h₁₁ using 1 <;> first | rfl | norm_num [scaleA, scaleC, P_one, x, y]

def planarA : ℝ := deriv (fun t => P (scaleA t) (scaleC t)) 0 / P 1 1

def planarH : Matrix (Fin 2) (Fin 2) ℝ := (P 1 1)⁻¹ • PH 1 1

def planarD : Matrix (Fin 2) (Fin 2) ℝ :=
  (P 1 1)⁻¹ • deriv (fun t => PH (scaleA t) (scaleC t)) 0

theorem planarA_eq : planarA = 23 / 24 := by
  rw [planarA, hasDerivAt_P.deriv, P_one]
  norm_num

theorem planarH_eq : planarH = !![13 / 8, 15 / 8; 15 / 8, 93 / 8] := by
  rw [planarH, PH_one, P_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem planarD_eq : planarD = !![359 / 96, 263 / 96; 263 / 96, 1543 / 96] := by
  rw [planarD, hasDerivAt_PH.deriv, P_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-! ## Product with one interval -/

def w : Fin 3 → ℝ := ![1, k, 2 / 11]

def block (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, r]

def A : ℝ := planarA + w 2

def H : Matrix (Fin 3) (Fin 3) ℝ := block planarH 1

def D : Matrix (Fin 3) (Fin 3) ℝ :=
  block (planarD + w 2 • planarH) (3 * w 2 + planarA)

theorem A_eq : A = 301 / 264 := by norm_num [A, planarA_eq, w]

theorem A_pos : 0 < A := by rw [A_eq]; norm_num

theorem H_eq : H = !![13 / 8, 15 / 8, 0; 15 / 8, 93 / 8, 0; 0, 0, 1] := by
  rw [H, planarH_eq]
  rfl

theorem det_H : H.det = 123 / 8 := by
  rw [H_eq, det_fin_three]
  norm_num

theorem hasDerivAt_block {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ → ℝ} {r' t : ℝ}
    (hM : HasDerivAt M M' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun u => block (M u) (r u)) (block M' r') t := by
  change HasDerivAt (𝕜 := ℝ) (F := Fin 2 → Fin 2 → ℝ) _ _ _ at hM
  have h (i j : Fin 2) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
  change HasDerivAt (𝕜 := ℝ) (F := Fin 3 → Fin 3 → ℝ) _ _ _
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact h 0 0 | exact h 0 1 | exact h 1 0 | exact h 1 1
          | exact hr | exact hasDerivAt_const t (0 : ℝ)

def intervalScale (t : ℝ) : ℝ := 1 + t * w 2

theorem hasDerivAt_intervalScale : HasDerivAt intervalScale (w 2) 0 := by
  unfold intervalScale
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (w 2)).const_add 1

/-- Differentiate the product volume under simultaneous rescaling of the first
and third planar generators and the interval, omitting the common factor 8. -/
theorem hasDerivAt_productVol :
    HasDerivAt (fun t => P (scaleA t) (scaleC t) * intervalScale t) (P 1 1 * A) 0 := by
  convert hasDerivAt_P.mul hasDerivAt_intervalScale using 1
  norm_num [A_eq, scaleA, scaleC, intervalScale, P_one, w]

/-- The interval contributes one power of its length in the planar block
and three powers in the last entry of the unnormalized second moment. -/
def productMoment (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  block (intervalScale t • PH (scaleA t) (scaleC t))
    (P (scaleA t) (scaleC t) * intervalScale t ^ 3)

theorem productMoment_zero : productMoment 0 = P 1 1 • H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [productMoment, scaleA, scaleC, intervalScale, block, H_eq, P_one, PH_one]

theorem hasDerivAt_productMoment : HasDerivAt productMoment (P 1 1 • D) 0 := by
  have hi := hasDerivAt_intervalScale
  convert hasDerivAt_block (hi.smul hasDerivAt_PH) (hasDerivAt_P.mul (hi.pow 3)) using 1
  all_goals
    first | rfl | (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, planarD_eq, planarH_eq, planarA_eq, block, scaleA, scaleC,
        P_one, PH_one, intervalScale, w])

/-- The normalized determinant when the input matrix is three times covariance. -/
def normalized (M : Matrix (Fin 3) (Fin 3) ℝ) (vol : ℝ) : ℝ :=
  12 ^ 3 * ((1 / 3 : ℝ) • M).det / vol ^ 2

theorem normalized_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ) :
    normalized M (8 * p) = M.det / p ^ 2 := by
  rw [normalized, det_smul, Fintype.card_fin]
  ring

def baseValue : ℝ := normalized H (8 * P 1 1)

theorem baseValue_eq : baseValue = 123 / 128 := by
  rw [baseValue, normalized_eq, det_H, P_one]
  norm_num

/-- The matrix pencil in the original coordinates, before whitening. -/
def pencil (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := H + s • (A⁻¹ • D - H)

def z : Fin 3 → ℝ := A⁻¹ • w

/-- Section 7's polynomial formula, with the factor for the base body included. -/
def J (s : ℝ) : ℝ :=
  baseValue * ((1 - s) ^ 2 * (pencil s).det +
    s ^ 2 * (3 - 2 * s) * (z ⬝ᵥ (pencil s).adjugate *ᵥ z)) / H.det

def quintic (s : ℝ) : ℝ :=
  123 / 128 + 803 / 38528 * s - 5035591 / 11596928 * s ^ 2 +
  134934063 / 498667904 * s ^ 3 + 4611410309 / 32834164804 * s ^ 4 +
  19102512 / 8208541201 * s ^ 5

theorem J_eq_quintic (s : ℝ) : J s = quintic s := by
  rw [J, baseValue_eq, det_H, Matrix.det_fin_three, Matrix.adjugate_fin_three]
  norm_num [pencil, z, H_eq, A_eq, D, block, planarD_eq, planarH_eq, planarA_eq,
    w, k, mulVec, dotProduct, Fin.sum_univ_succ, quintic]
  ring

/-! ## Exact tests and uniqueness -/

def Jprime (s : ℝ) : ℝ :=
  803 / 38528 - 2 * (5035591 / 11596928) * s +
  3 * (134934063 / 498667904) * s ^ 2 + 4 * (4611410309 / 32834164804) * s ^ 3 +
  5 * (19102512 / 8208541201) * s ^ 4

theorem hasDerivAt_J (s : ℝ) : HasDerivAt J (Jprime s) s := by
  rw [show J = quintic from funext J_eq_quintic]
  have hs := hasDerivAt_id' s
  have h₁ := (hs.const_mul (803 / 38528)).const_add (123 / 128)
  have h₂ := h₁.sub ((hs.pow 2).const_mul (5035591 / 11596928))
  have h₃ := h₂.add ((hs.pow 3).const_mul (134934063 / 498667904))
  have h₄ := h₃.add ((hs.pow 4).const_mul (4611410309 / 32834164804))
  convert h₄.add ((hs.pow 5).const_mul (19102512 / 8208541201)) using 1
  · rfl
  · norm_num [Jprime]
    ring

theorem deriv_J (s : ℝ) : deriv J s = Jprime s := (hasDerivAt_J s).deriv

theorem continuous_J : Continuous J := continuous_iff_continuousAt.mpr fun s =>
  (hasDerivAt_J s).continuousAt

theorem J_zero : J 0 = 123 / 128 := by norm_num [J_eq_quintic, quintic]

theorem deriv_J_zero_pos : 0 < deriv J 0 := by norm_num [deriv_J, Jprime]

theorem test_deriv : 47 / 100000 < deriv J (3 / 125) := by
  norm_num [deriv_J, Jprime]

theorem test_gap_zero : 25 / 100000 < J (3 / 125) - J 0 := by
  norm_num [J_eq_quintic, quintic]

theorem test_gap_one : 26 / 100000 < J (3 / 125) - J 1 := by
  norm_num [J_eq_quintic, quintic]

/-- The coefficient of the squared displacement in the exact Taylor formula. -/
def remainder (s t : ℝ) : ℝ :=
  -(5035591 / 11596928) + 134934063 / 498667904 * (t + 2 * s) +
  4611410309 / 32834164804 * (t ^ 2 + 2 * s * t + 3 * s ^ 2) +
  19102512 / 8208541201 * (t ^ 3 + 2 * s * t ^ 2 + 3 * s ^ 2 * t + 4 * s ^ 3)

theorem J_expand (s t : ℝ) :
    J t = J s + (t - s) * deriv J s + (t - s) ^ 2 * remainder s t := by
  rw [J_eq_quintic t, J_eq_quintic s, deriv_J]
  unfold quintic Jprime remainder
  ring

theorem remainder_mono {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (remainder s) (Ici 0) := by
  intro t ht u hu htu
  change 0 ≤ t at ht
  change 0 ≤ u at hu
  unfold remainder
  gcongr

/-- Positivity of the last three coefficients makes the remainder largest at 1.
When the tangent at s lies above J at 1 it therefore lies strictly above J off s. -/
theorem lt_tangent {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ s) (h : J 1 < J s + (1 - s) * deriv J s) :
    J t < J s + (t - s) * deriv J s := by
  have hr : remainder s 1 < 0 := by
    apply neg_of_mul_neg_right _ (sq_nonneg (1 - s))
    linarith only [h, J_expand s 1]
  have hr' := (remainder_mono hs ht.1 zero_le_one ht.2).trans_lt hr
  rw [J_expand s t]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hr')

theorem lt_test_of_lt {t : ℝ} (ht : 0 ≤ t) (hlt : t < 3 / 125) : J t < J (3 / 125) := by
  have hd : 0 < deriv J (3 / 125) := by linarith only [test_deriv]
  have h : J 1 < J (3 / 125) + (1 - 3 / 125) * deriv J (3 / 125) := by
    linarith only [test_gap_one, hd]
  exact (lt_tangent (by norm_num) ⟨ht, by linarith⟩ hlt.ne h).trans
    (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hd))

theorem strict_max_of_stationary {s : ℝ} (hs : 0 ≤ s)
    (hstat : deriv J s = 0) (hgap : J 1 < J s) :
    ∀ t ∈ Icc (0 : ℝ) 1, t ≠ s → J t < J s := by
  intro t ht hne
  have h := lt_tangent hs ht hne (by simpa [hstat] using hgap)
  simpa [hstat] using h

/-- The maximum for the compactified parameter, including the two quantitative
endpoint comparisons and the fraction remaining after deletion. -/
theorem exists_strict_max :
    ∃ s ∈ Ioo (3 / 125 : ℝ) 1, HasDerivAt J 0 s ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≠ s → J t < J s) ∧
      25 / 100000 < J s - J 0 ∧ 26 / 100000 < J s - J 1 ∧
      1 - s < 976 / 1000 := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    continuous_J.continuousOn
  have htest : J (3 / 125) ≤ J s := isMaxOn_iff.mp hmax _ (by norm_num)
  have hg₀ : 25 / 100000 < J s - J 0 := by linarith only [test_gap_zero, htest]
  have hg₁ : 26 / 100000 < J s - J 1 := by linarith only [test_gap_one, htest]
  have hs₀ : 0 < s := hs.1.lt_of_ne (by rintro rfl; linarith only [hg₀])
  have hs₁ : s < 1 := hs.2.lt_of_ne (by rintro rfl; linarith only [hg₁])
  have hstat := (hmax.isLocalMaxOn.isLocalMax (Icc_mem_nhds hs₀ hs₁)).deriv_eq_zero
  have hlt : 3 / 125 < s := by
    rcases lt_trichotomy s (3 / 125) with h | h | h
    · exact ((lt_test_of_lt hs.1 h).not_ge htest).elim
    · rw [h] at hstat
      linarith only [test_deriv, hstat]
    · exact h
  refine ⟨s, ⟨hlt, hs₁⟩, ?_, strict_max_of_stationary hs.1 hstat (by linarith only [hg₁]),
    hg₀, hg₁, by linarith only [hlt]⟩
  exact hstat ▸ (hasDerivAt_J s).differentiableAt.hasDerivAt

theorem existsUnique_max : ∃! s, s ∈ Icc (0 : ℝ) 1 ∧ IsMaxOn J (Icc 0 1) s := by
  obtain ⟨s, hs, _, hstrict, _⟩ := exists_strict_max
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
  refine ⟨s, ⟨hs', isMaxOn_iff.mpr ?_⟩, ?_⟩
  · intro t ht
    rcases eq_or_ne t s with rfl | hne
    · exact le_rfl
    · exact (hstrict t ht hne).le
  · rintro t ⟨ht, hm⟩
    exact by_contra fun hne => (hstrict t ht hne).not_ge (isMaxOn_iff.mp hm s hs')

/-- The trapezoidal error for the derivative is positive. In particular, a
later nonnegative stationary point has strictly smaller value. -/
theorem stationary_values {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ds : deriv J s = 0) (dt : deriv J t = 0) : J t < J s := by
  have ht := hs.trans_lt hst
  have h : (t - s) * (deriv J s + deriv J t) - 2 * (J t - J s) =
      (t - s) ^ 3 * (134934063 / 498667904 + 2 * (4611410309 / 32834164804) * (s + t) +
        19102512 / 8208541201 * (3 * s ^ 2 + 4 * s * t + 3 * t ^ 2)) := by
    rw [deriv_J, deriv_J, J_eq_quintic, J_eq_quintic]
    unfold Jprime quintic
    ring
  have hpos : 0 < (t - s) * (deriv J s + deriv J t) - 2 * (J t - J s) := by
    rw [h]
    have : 0 < t - s := sub_pos.mpr hst
    positivity
  rw [ds, dt] at hpos
  linarith only [hpos]

open scoped Topology in
theorem not_localMax_of_previous_stationary {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ds : deriv J s = 0) : ¬ IsLocalMax J t := by
  intro hm
  have dt := hm.deriv_eq_zero
  have ht := hs.trans hst.le
  have hr : 0 < remainder t s := by
    apply pos_of_mul_pos_right _ (sq_nonneg (s - t))
    have h := J_expand t s
    rw [dt] at h
    linarith only [h, stationary_values hs hst ds dt]
  have he : ∀ᶠ u in 𝓝 t, J u ≤ J t := hm
  obtain ⟨l, r, hlr, hsub⟩ := he.exists_Ioo_subset
  obtain ⟨u, htu, hur⟩ := exists_between hlr.2
  have hu : J u ≤ J t := hsub ⟨hlr.1.trans htu, hur⟩
  have hru := hr.trans_le (remainder_mono ht hs (ht.trans htu.le) (hst.trans htu).le)
  have hpos := mul_pos (pow_pos (sub_pos.mpr htu) 2) hru
  rw [J_expand t u, dt] at hu
  linarith only [hu, hpos]

theorem existsUnique_interior_localMax : ∃! s, s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax J s := by
  obtain ⟨s, hs, hm⟩ := existsUnique_max.exists
  have htest : J (3 / 125) ≤ J s := isMaxOn_iff.mp hm _ (by norm_num)
  have hs₀ : 0 < s := hs.1.lt_of_ne (by rintro rfl; linarith only [htest, test_gap_zero])
  have hs₁ : s < 1 := hs.2.lt_of_ne (by rintro rfl; linarith only [htest, test_gap_one])
  have hloc := hm.isLocalMaxOn.isLocalMax (Icc_mem_nhds hs₀ hs₁)
  refine ⟨s, ⟨⟨hs₀, hs₁⟩, hloc⟩, ?_⟩
  rintro t ⟨ht, htloc⟩
  rcases lt_trichotomy t s with h | h | h
  · exact (not_localMax_of_previous_stationary ht.1.le h htloc.deriv_eq_zero hloc).elim
  · exact h
  · exact (not_localMax_of_previous_stationary hs.1 h hloc.deriv_eq_zero htloc).elim

/-! ## Recovering the length and the original covariance formula -/

/-- Rank-one determinant expansion in dimension three, including singular matrices. -/
theorem det_rank_one (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (r : ℝ) :
    (M + r • vecMulVec v v).det = M.det + r * (v ⬝ᵥ M.adjugate *ᵥ v) := by
  rw [det_fin_three, det_fin_three, adjugate_fin_three]
  simp [vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

def param (b : ℝ) : ℝ := A * b / (1 + A * b)

def lengthOf (s : ℝ) : ℝ := s / (A * (1 - s))

def vol (b : ℝ) : ℝ := 8 * (P 1 1 * (1 + A * b))

def threeCov (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + A * b)⁻¹ • (H + b • D + (b ^ 2 * (3 + A * b)) • vecMulVec w w)

def lengthValue (b : ℝ) : ℝ := normalized (threeCov b) (vol b)

theorem denom_pos {b : ℝ} (hb : 0 ≤ b) : 0 < 1 + A * b :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg A_pos.le hb)

theorem vol_pos {b : ℝ} (hb : 0 ≤ b) : 0 < vol b := by
  rw [vol, P_one]
  have := denom_pos hb
  positivity

theorem vol_zero : vol 0 = 32 := by norm_num [vol, P_one]

theorem param_mem {b : ℝ} (hb : 0 ≤ b) : param b ∈ Ico (0 : ℝ) 1 := by
  have h := denom_pos hb
  exact ⟨div_nonneg (mul_nonneg A_pos.le hb) h.le,
    (div_lt_one h).mpr (lt_add_of_pos_left _ one_pos)⟩

theorem lengthOf_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < lengthOf s :=
  div_pos hs.1 (mul_pos A_pos (sub_pos.mpr hs.2))

theorem param_lengthOf {s : ℝ} (hs : s < 1) : param (lengthOf s) = s := by
  unfold param lengthOf
  have h₁ := A_pos.ne'
  have h₂ := (sub_pos.mpr hs).ne'
  rw [show A * (s / (A * (1 - s))) = s / (1 - s) by field_simp,
    show 1 + s / (1 - s) = 1 / (1 - s) by field_simp; ring]
  field_simp

theorem lengthOf_param {b : ℝ} (hb : 0 ≤ b) : lengthOf (param b) = b := by
  have hA := A_pos.ne'
  have h := (denom_pos hb).ne'
  unfold lengthOf param
  rw [show 1 - A * b / (1 + A * b) = 1 / (1 + A * b) by field_simp; ring]
  field_simp

theorem deletion_fraction {b : ℝ} (hb : 0 ≤ b) :
    vol 0 / vol b = 1 - param b := by
  have h := (denom_pos hb).ne'
  rw [vol_zero, vol, P_one, param]
  field_simp
  ring

theorem threeCov_eq {b : ℝ} (hb : 0 ≤ b) :
    threeCov b = pencil (param b) +
      (b ^ 2 * (3 + A * b) / (1 + A * b)) • vecMulVec w w := by
  have hA := A_pos.ne'
  have h := (denom_pos hb).ne'
  ext i j
  simp only [threeCov, pencil, param, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The normalized determinant computed directly from the original moments equals
the matrix polynomial at the corresponding compactified parameter. -/
theorem lengthValue_eq_J {b : ℝ} (hb : 0 ≤ b) : lengthValue b = J (param b) := by
  have hA := A_pos.ne'
  have h := (denom_pos hb).ne'
  rw [lengthValue, vol, normalized_eq, threeCov_eq hb, det_rank_one, J, baseValue_eq,
    det_H, P_one]
  simp only [z, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  unfold param
  field_simp
  ring

theorem lengthValue_zero : lengthValue 0 = J 0 := by
  rw [lengthValue_eq_J le_rfl]
  simp [param]

open Filter
open scoped Topology

theorem hasDerivAt_param {b : ℝ} (hb : 0 ≤ b) :
    HasDerivAt param (A / (1 + A * b) ^ 2) b := by
  have h := (hasDerivAt_id' b).const_mul A
  convert h.div (h.const_add 1) (denom_pos hb).ne' using 1 <;> first | rfl | ring

theorem tendsto_param : Tendsto param atTop (𝓝 1) := by
  have h : Tendsto (fun b : ℝ => 1 + A * b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop A_pos)
  have h' : Tendsto (fun b => 1 - (1 + A * b)⁻¹) atTop (𝓝 (1 - (0 : ℝ))) :=
    tendsto_const_nhds.sub h.inv_tendsto_atTop
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have := (denom_pos hb).ne'
  unfold param
  field_simp
  ring

theorem tendsto_lengthValue : Tendsto lengthValue atTop (𝓝 (J 1)) := by
  refine (continuous_J.continuousAt.tendsto.comp tendsto_param).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  exact (lengthValue_eq_J hb).symm

theorem stationary_length_of_param {b : ℝ} (hb : 0 < b)
    (hstat : HasDerivAt J 0 (param b)) : HasDerivAt lengthValue 0 b := by
  have h := hstat.comp b (hasDerivAt_param hb.le)
  rw [zero_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hb] with t ht
  exact lengthValue_eq_J ht.le

/-- The example in the original length variable, with the value at infinity
specified by `tendsto_lengthValue`. -/
theorem exists_strict_length_max :
    ∃ b : ℝ, 0 < b ∧ 3 / 125 < param b ∧ HasDerivAt lengthValue 0 b ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ b → lengthValue t < lengthValue b) ∧
      25 / 100000 < lengthValue b - lengthValue 0 ∧
      26 / 100000 < lengthValue b - J 1 ∧
      vol 0 / vol b < 976 / 1000 := by
  obtain ⟨s, hs, hstat, hstrict, hzero, hone, hdel⟩ := exists_strict_max
  have hb : 0 < lengthOf s := lengthOf_pos ⟨by linarith [hs.1], hs.2⟩
  have he := param_lengthOf hs.2
  have hv := (lengthValue_eq_J hb.le).trans (congrArg J he)
  refine ⟨lengthOf s, hb, he.symm ▸ hs.1, stationary_length_of_param hb ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact hstat
  · intro t ht hne
    have ht' := param_mem ht
    have hne' : param t ≠ s := fun h => hne ((lengthOf_param ht).symm.trans (congrArg lengthOf h))
    rw [lengthValue_eq_J ht, hv]
    exact hstrict _ ⟨ht'.1, ht'.2.le⟩ hne'
  · rw [hv, lengthValue_zero]
    exact hzero
  · rw [hv]
    exact hone
  · rw [deletion_fraction hb.le, he]
    exact hdel

end Stationary.Five
