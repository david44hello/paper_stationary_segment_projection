-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.CubeCLTDefs
public import Stationary.CubeEvalExp
public import Stationary.CubeEvalGaussian

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace Stationary.CubeEval

open Stationary.CubeCLT

local notation "γ" => gaussianReal 0 1
local notation "ρ" => Measure.prod (expMeasure 1) γ

local instance exp_prob : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-- The conditioning event projected onto the first two coordinates. -/
def cut : Set (ℝ × ℝ) := {z | 2 * z.2 ≤ z.1}

lemma cut_measurable : MeasurableSet cut :=
  measurableSet_le (by fun_prop) (by fun_prop)

lemma region_measurable : MeasurableSet region := by
  unfold region W
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- The restriction involves only the first two factors, so the last one separates. -/
lemma separate_H (f : ℝ × ℝ → ℝ) (k : ℝ → ℝ) :
    (∫ x in region, f (x.1, x.2.1) * k x.2.2 ∂limitLaw) =
      (∫ z in cut, f z ∂ρ) * (∫ h, k h ∂γ) := by
  rw [← integral_indicator region_measurable, limitLaw,
    ← (measurePreserving_prodAssoc (expMeasure 1) γ γ).integral_comp
      MeasurableEquiv.prodAssoc.measurableEmbedding,
    ← integral_indicator cut_measurable, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have h : MeasurableEquiv.prodAssoc z ∈ region ↔ z.1 ∈ cut := sub_nonneg
  by_cases hz : z.1 ∈ cut
  · rw [Set.indicator_of_mem (h.mpr hz), Set.indicator_of_mem hz]
    rfl
  · rw [Set.indicator_of_notMem (mt h.mp hz), Set.indicator_of_notMem hz, zero_mul]

lemma reduce_pair (f : ℝ × ℝ → ℝ) :
    (∫ x in region, f (x.1, x.2.1) ∂limitLaw) = ∫ z in cut, f z ∂ρ := by
  simpa using separate_H f (fun _ => 1)

/-- Integrate out the exponential, splitting at the change of cutoff at zero. -/
lemma integrate_E (f : ℝ × ℝ → ℝ) (hf : Integrable f ρ) :
    (∫ z in cut, f z ∂ρ) =
      (∫ g in Iic 0, ∫ e in Ici (2*g), f (e, g) ∂expMeasure 1 ∂γ) +
      (∫ g in Ioi 0, ∫ e in Ici (2*g), f (e, g) ∂expMeasure 1 ∂γ) := by
  have hi := hf.indicator cut_measurable
  have he (g : ℝ) : (∫ e, cut.indicator f (e, g) ∂expMeasure 1) =
      ∫ e in Ici (2*g), f (e, g) ∂expMeasure 1 := by
    rw [← integral_indicator measurableSet_Ici]
    rfl
  rw [← integral_indicator cut_measurable, integral_prod_symm _ hi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      hi.integral_prod_right.integrableOn hi.integral_prod_right.integrableOn]
  simp_rw [he]

lemma cutoff_left {g : ℝ} (hg : g ∈ Iic 0) : max 0 (2*g) = 0 :=
  max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hg)

lemma cutoff_right {g : ℝ} (hg : g ∈ Ioi 0) : max 0 (2*g) = 2*g :=
  max_eq_right (mul_nonneg (by norm_num) (mem_Ioi.mp hg).le)

lemma cut_mass : (∫ _ in cut, (1 : ℝ) ∂ρ) = P := by
  rw [integrate_E _ (integrable_const _)]
  simp_rw [exp_tail_mass]
  unfold P
  congr 1
  · rw [← gaussian_half]
    exact setIntegral_congr_fun measurableSet_Iic fun g hg => by simp [cutoff_left hg]
  · rw [← gaussian_tilt]
    exact setIntegral_congr_fun measurableSet_Ioi fun g hg => by simp [cutoff_right hg]

theorem limitLaw_region : limitLaw.real region = P := by
  have h := reduce_pair (fun _ => 1)
  rw [cut_mass, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

theorem limitLaw_region_pos : 0 < limitLaw.real region := by
  rw [limitLaw_region]
  exact P_pos

theorem condAvg_H_sq : condAvg limitLaw (fun x => x.2.2^2) = 1 := by
  have h := separate_H (fun _ => 1) (fun y => y^2)
  simp only [one_mul, cut_mass, gaussian_sq, mul_one] at h
  rw [condAvg, h, limitLaw_region, div_self P_pos.ne']

/-- On the negative half-line, the mean excess is 1 - 2g. -/
lemma gaussian_left_excess :
    (∫ g in Iic 0, 1 - 2*g ∂γ) = 1 / 2 + 2*c := by
  rw [integral_sub (integrable_const _) (gaussian_int.const_mul 2).integrableOn,
    gaussian_half, integral_const_mul, gaussian_half_first]
  ring

lemma gaussian_left_excess_mul :
    (∫ g in Iic 0, g - 2*g^2 ∂γ) = -c - 1 := by
  rw [integral_sub gaussian_int.integrableOn (gaussian_sq_int.const_mul 2).integrableOn,
    gaussian_half_first, integral_const_mul, gaussian_half_sq]
  ring

lemma integral_W : (∫ x in region, W x ∂limitLaw) = P + 2*c := by
  have hi : Integrable (fun z : ℝ × ℝ => z.1 - 2*z.2) ρ :=
    (exp_int.comp_fst γ).sub ((gaussian_int.const_mul 2).comp_snd (expMeasure 1))
  unfold W
  rw [reduce_pair (fun z => z.1 - 2*z.2), integrate_E _ hi]
  simp_rw [exp_tail_excess]
  calc
    _ = (∫ g in Iic 0, 1 - 2*g ∂γ) + (∫ g in Ioi 0, Real.exp (-(2*g)) ∂γ) := by
      congr 1
      · exact setIntegral_congr_fun measurableSet_Iic fun g hg => by simp [cutoff_left hg]
      · exact setIntegral_congr_fun measurableSet_Ioi fun g hg => by simp [cutoff_right hg]
    _ = P + 2*c := by rw [gaussian_left_excess, gaussian_tilt, P]; ring

lemma integral_G : (∫ x in region, x.2.1 ∂limitLaw) = -2*M := by
  rw [reduce_pair (fun z => z.2), integrate_E _ (gaussian_int.comp_snd (expMeasure 1))]
  simp_rw [exp_tail_const]
  calc
    _ = (∫ g in Iic 0, g ∂γ) + (∫ g in Ioi 0, Real.exp (-(2*g)) * g ∂γ) := by
      congr 1
      · exact setIntegral_congr_fun measurableSet_Iic fun g hg => by simp [cutoff_left hg]
      · exact setIntegral_congr_fun measurableSet_Ioi fun g hg => by simp [cutoff_right hg]
    _ = -2*M := by rw [gaussian_half_first, gaussian_tilt_first]; ring

lemma integral_WG : (∫ x in region, W x * x.2.1 ∂limitLaw) = -1 - 2*M := by
  have hi : Integrable (fun z : ℝ × ℝ => (z.1 - 2*z.2) * z.2) ρ := by
    refine ((exp_int.mul_prod gaussian_int).sub
      ((gaussian_sq_int.const_mul 2).comp_snd (expMeasure 1))).congr (ae_of_all _ fun z => ?_)
    dsimp
    ring
  unfold W
  rw [reduce_pair (fun z => (z.1 - 2*z.2) * z.2), integrate_E _ hi]
  simp_rw [integral_mul_const, exp_tail_excess]
  calc
    _ = (∫ g in Iic 0, g - 2*g^2 ∂γ) + (∫ g in Ioi 0, Real.exp (-(2*g)) * g ∂γ) := by
      congr 1
      · refine setIntegral_congr_fun measurableSet_Iic fun g hg => ?_
        simp [cutoff_left hg]
        ring
      · exact setIntegral_congr_fun measurableSet_Ioi fun g hg => by simp [cutoff_right hg]
    _ = -1 - 2*M := by rw [gaussian_left_excess_mul, gaussian_tilt_first]; ring

theorem condAvg_W : condAvg limitLaw W = pstar := by
  rw [condAvg, integral_W, limitLaw_region, add_div, div_self P_pos.ne', pstar]

theorem condAvg_G : condAvg limitLaw (fun x => x.2.1) = -2*M / P := by
  rw [condAvg, integral_G, limitLaw_region]

theorem condCov_W_G :
    condCov limitLaw W (fun x => x.2.1) = (-1 + 2*M*(pstar - 1)) / P := by
  rw [condCov, condAvg_W, condAvg_G, condAvg, integral_WG, limitLaw_region]
  ring

theorem scaled_condCov_W_G :
    2 / Real.sqrt 5 * condCov limitLaw W (fun x => x.2.1) = -β := by
  rw [condCov_W_G, β]
  ring

end Stationary.CubeEval
