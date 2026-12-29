-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTWeak
public import Stationary.CubeCLTBounds

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Stationary.CubeCLT

lemma coord_bounds (x : Triple) : |x.1| ≤ ‖x‖ ∧ |x.2.1| ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

lemma coeff_bounds (k : ℕ) :
    (coeff k).2.1 / Real.sqrt (4/5) ∈ Icc (0 : ℝ) 2 ∧ (coeff k).2.2 ∈ Icc (0 : ℝ) 1 := by
  have hk : 1 ≤ Real.sqrt ((k : ℝ) + 2) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hd : 1/2 ≤ Real.sqrt (4/5) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  simp only [coeff, mem_Icc]
  refine ⟨⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩, by positivity, ?_⟩
  · exact (inv_le_one_of_one_le₀ hk).trans (by linarith)
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact Real.sqrt_le_sqrt (by linarith)

lemma radial_bounds (k : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Real.exp (-e * (coeff k).1) ∈ Icc (0 : ℝ) 1 ∧
      deficit e (coeff k).1 ∈ Icc (0 : ℝ) (2*e) := by
  have ha : 0 ≤ (coeff k).1 := by simp only [coeff]; positivity
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) ha)
  refine ⟨⟨(Real.exp_pos _).le, h⟩, ?_, ?_⟩
  · rw [deficit_eq, ← radius_eq]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  · rw [deficit_eq, ← radius_eq]
    calc
      _ ≤ ((k : ℝ) + 2) * (e * (coeff k).1) := by
        gcongr
        linarith [Real.add_one_le_exp (-e * (coeff k).1)]
      _ ≤ 2 * e := by
        simp only [coeff]
        field_simp
        nlinarith [mul_nonneg he (Nat.cast_nonneg (α := ℝ) k)]

lemma adjusted_bound_aux {p c g h b d R : ℝ} (hR : 1 ≤ R)
    (hp : p ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) (2*R))
    (hg : |g| ≤ R) (hh : |h| ≤ R)
    (hb : b ∈ Icc (0:ℝ) 2) (hd : d ∈ Icc (0:ℝ) 1) :
    1 + ‖((c, p^2 * (d * g) + b * (p^2 * (4 - (d*h)^2) - c * (1+p)), p * (d*h)) : Triple)‖
      ≤ 20 * R^2 := by
  have hp' : |p| ≤ 1 := by rw [abs_of_nonneg hp.1]; exact hp.2
  have hp2 : |p^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hp'
  have hd' : |d| ≤ 1 := by rw [abs_of_nonneg hd.1]; exact hd.2
  have hdh : |d*h| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd').trans hh
  have hdg : |d*g| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd').trans hg
  have hc' : |c| ≤ 2*R := by rw [abs_of_nonneg hc.1]; exact hc.2
  have hp1 : |1+p| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h1 : |p^2 * (d*g)| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp2).trans hdg
  have h2 : |p^2 * (4 - (d*h)^2)| ≤ 4 + R^2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hp2).trans ((abs_sub _ _).trans ?_)
    rw [abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
  have h3 : |c * (1+p)| ≤ 2*R*2 := by rw [abs_mul]; gcongr
  have h4 : |b * (p^2 * (4 - (d*h)^2) - c * (1+p))| ≤ 2 * (4 + R^2 + 2*R*2) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_of_nonneg hb.1]; exact hb.2)
      ((abs_sub _ _).trans (add_le_add h2 h3)) (abs_nonneg _) (by norm_num)
  have h5 : |p*(d*h)| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp').trans hdh
  rw [← le_sub_iff_add_le', Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs]
  refine max_le (hc'.trans ?_) (max_le ((abs_add_le _ _).trans ((add_le_add h1 h4).trans ?_))
    (h5.trans ?_)) <;> nlinarith [sq_nonneg (R-1)]

lemma adjust_bound (x : Triple) (k : ℕ) (he : 0 ≤ x.1) :
    1 + ‖adjust (x, coeff k)‖ ≤ 20 * (1 + ‖x‖)^2 := by
  obtain ⟨he', hg, hh⟩ := coord_bounds x
  obtain ⟨hp, hc⟩ := radial_bounds k he
  obtain ⟨hb, hd⟩ := coeff_bounds k
  refine adjusted_bound_aux (by simp) hp ⟨hc.1, hc.2.trans ?_⟩
    (hg.trans (by linarith)) (hh.trans (by linarith)) hb hd
  linarith [le_abs_self x.1]

def powerDom (d : ℕ) (x : Triple) : ℝ :=
  1 + |x.1|^d + |x.2.1|^d + |x.2.2|^d

lemma powerDom_le (x : Triple) (d : ℕ) : (1 + ‖x‖)^d ≤ 2^d * powerDom d x := by
  have h₁ : 1 ≤ powerDom d x := by
    unfold powerDom
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have h₂ : ‖x‖^d ≤ powerDom d x := by
    simp only [Prod.norm_def, Real.norm_eq_abs, powerDom]
    rcases max_choice |x.1| (max |x.2.1| |x.2.2|) with h | h
    · rw [h]
      linarith [show 0 ≤ |x.2.1|^d by positivity, show 0 ≤ |x.2.2|^d by positivity]
    rw [h]
    rcases max_choice |x.2.1| |x.2.2| with h' | h' <;> rw [h'] <;>
      linarith [show 0 ≤ |x.1|^d by positivity, show 0 ≤ |x.2.1|^d by positivity,
        show 0 ≤ |x.2.2|^d by positivity]
  rcases le_total ‖x‖ 1 with hx | hx
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ (2:ℝ)) d).trans
      (le_mul_of_one_le_right (by positivity) h₁)
  calc
    _ ≤ (2 * ‖x‖)^d := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow]; gcongr

end Stationary.CubeCLT
