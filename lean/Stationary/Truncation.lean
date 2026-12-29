-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.VarianceLimit

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Zoom
variable {c L : ℝ}

theorem zero_second (hL : 0 < L) : second 0 L = L^2/3 := by
  have h : -L ≤ L := by linarith
  unfold second expectation mass window gauss
  simp only [neg_zero,zero_mul,zero_div,Real.exp_zero,one_mul]
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h, integral_pow]
  rw [max_eq_left (by linarith : 0 ≤ L - -L)]
  norm_num
  field_simp
  ring

theorem parts (c : ℝ) (hL : 0 < L) :
    mass c L - c * (∫ x in window L, gauss c x * x^2) = 2 * L * gauss c L := by
  have h : -L ≤ L := by linarith
  have hc : Continuous (gauss c) := by unfold gauss; fun_prop
  have hder (x : ℝ) : HasDerivAt (fun t => t * gauss c t)
      (gauss c x - c * (gauss c x * x^2)) x := by
    have hx := hasDerivAt_id' x
    unfold gauss
    convert hx.mul ((((hx.fun_pow 2).const_mul (-c)).div_const 2).exp) using 1
    ring
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => gauss c x - c * (gauss c x * x^2)) (a := -L) (b := L)
    (fun x _ => hder x) ((by fun_prop : Continuous (fun x => gauss c x -
      c * (gauss c x * x^2))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc,
    integral_sub (hc.continuousOn.integrableOn_compact isCompact_Icc)
      ((by fun_prop : ContinuousOn (fun x => c * (gauss c x * x^2)) (Icc (-L) L)).integrableOn_compact
        isCompact_Icc), integral_const_mul] at hcalc
  have he : gauss c (-L) = gauss c L := by simp [gauss]
  rw [he] at hcalc
  exact hcalc.trans (by ring)

theorem mass_mono (c : ℝ) (h : 1 ≤ L) : mass c 1 ≤ mass c L := by
  have hi : IntegrableOn (gauss c) (window L) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by unfold gauss; fun_prop)
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall fun _ hx => ⟨(neg_le_neg h).trans hx.1, hx.2.trans h⟩)

theorem second_tendsto (hc : 0 < c) :
    Tendsto (second c) atTop (𝓝 (1/c)) := by
  have hm := mass_pos c zero_lt_one
  have hbd : Tendsto (fun L : ℝ => (4 / (c * mass c 1))/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (fun L : ℝ => 2*L*gauss c L / mass c L) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with L hL
      exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (mass_pos c hL).le
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hpos : 0 < L := by linarith
    have he : c * L^2 / 2 ≤ Real.exp (c * L^2 / 2) := by
      linarith only [Real.add_one_le_exp (c * L^2 / 2)]
    have hg : gauss c L ≤ 1 / (c * L^2 / 2) := by
      rw [gauss, neg_mul, neg_div, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) he
    refine le_trans (div_le_div₀ ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * L))
      hm (mass_mono c hL)) ?_
    · positivity
    apply le_of_eq
    field_simp
    norm_num
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht).div_const c
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [← parts c hL, second, expectation]
  have hp := mass_pos c hL
  field_simp
  ring

theorem all_windows {v d B : ℝ} (hc : 0 ≤ c)
    (h : ∀ L : ℝ, 0 < L → v + d^2 * second c L ≤ B) :
    v ≤ B ∧ d^2 ≤ (B-v)*c := by
  rcases hc.eq_or_lt with rfl | hc
  · have hi (L : ℝ) (hL : 0 < L) : v + d^2 * (L^2/3) ≤ B := by
      simpa only [zero_second hL] using h L hL
    have hv : v ≤ B := by linarith [hi 1 zero_lt_one,sq_nonneg d]
    have hd : d = 0 := by
      by_contra hn
      have hpos := abs_pos.mpr hn
      have hh : 0 < 3*(B-v)+1 := by linarith
      have hf := hi _ (div_pos hh hpos)
      rw [div_pow, sq_abs] at hf
      field_simp at hf
      nlinarith [sq_nonneg (3*(B-v))]
    exact ⟨hv, by simp [hd]⟩
  have hh : v + d^2 * (1/c) ≤ B :=
    le_of_tendsto ((second_tendsto hc).const_mul (d^2) |>.const_add v)
      ((eventually_gt_atTop 0).mono fun _ hL => h _ hL)
  constructor
  · exact le_trans (le_add_of_nonneg_right (by positivity)) hh
  · rw [← div_le_iff₀ hc, le_sub_iff_add_le']
    rw [div_eq_mul_one_div (d^2) c]
    exact hh

end Zoom

end Stationary
