-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Perspective
public import Stationary.Optimize

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof

variable {h : ℕ} {B : ℝ → Set (Vec h)} {J : Set ℝ} {t p q : ℝ}

theorem log_factor (a : ℝ) : Expansion (fun y => Real.log (factor a y)) 0 a (-a^2) := by
  have hlim : Tendsto (fun y : ℝ => |y| * |a|^3 / (1 - |-a*y|)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => |y| * |a|^3 / (1 - |-a*y|)) 0 := by
      fun_prop (disch := simp)
    simpa using hc.tendsto
  unfold Expansion
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hlim.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ => abs_nonneg _) ?_
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, |-a*y| < 1 :=
    (show ContinuousAt (fun y : ℝ => |-a*y|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hne
  change y ≠ 0 at hne
  have H := Real.abs_log_sub_add_sum_range_le hy 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one] at H
  rw [Function.comp_apply,zero_add,factor_zero,Real.log_one,sub_zero,abs_div,
    abs_of_nonneg (sq_nonneg y)]
  refine le_trans (div_le_div_of_nonneg_right (b := |-a*y|^3 / (1-|-a*y|)) ?_ (sq_nonneg y)) ?_
  · rw [show factor a y = 1 - -a*y by unfold factor; ring]
    convert H using 2
    norm_num
    ring
  · rw [abs_mul, abs_neg, mul_pow, pow_succ |y| 2, sq_abs]
    exact le_of_eq (by field_simp)

theorem perspective_expansion (s : Sections B J) (ht : t ∈ J)
    (hex : Expansion (fun y => Real.log (volume.real (B y))) t p q) (a : ℝ) :
    Expansion (fun y => Real.log (volume.real (perspective B t a y))) 0
      (h*a+p) (-(h*a^2+2*a*p-q)) := by
  have hf : Tendsto (factor a) (𝓝[≠] 0) (𝓝 1) := by
    have hf := (show ContinuousAt (factor a) 0 by unfold factor; fun_prop).tendsto
    rw [factor_zero] at hf
    exact hf.mono_left nhdsWithin_le_nhds
  have hf' : ∀ᶠ y in 𝓝[≠] (0:ℝ), 0 < factor a y := hf.eventually (lt_mem_nhds zero_lt_one)
  have hg : Tendsto (fun y => y / factor a y) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hv := (tendsto_id.mono_left nhdsWithin_le_nhds).div hf one_ne_zero
      rw [zero_div] at hv
      exact hv
    · filter_upwards [self_mem_nhdsWithin,hf'] with y hy hp
      exact div_ne_zero (show y ≠ 0 from hy) hp.ne'
  have he := hex.comp hg
  have hlog := log_factor a
  unfold Expansion at hlog ⊢
  have hi := hf.inv₀ one_ne_zero
  rw [inv_one] at hi
  have hlim := ((hlog.const_mul (h:ℝ)).add (he.div (hf.pow 2) (by norm_num))).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub hi).const_mul (p*a))
  have hlast := hlim.add (((hi.pow 2).sub_const 1).const_mul (q/2))
  simp only [one_pow,sub_self,mul_zero,zero_div,add_zero] at hlast
  apply hlast.congr'
  have hdom := (s.perspective_sections t a).isOpen.mem_nhds (domain_zero ht a)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hdom] with y hy hyn
  have hy' : y ≠ 0 := hy
  have hpy : 0 < factor a y := hyn.1
  have hvol := (s.body _ hyn.2).vol_pos
  simp only [Function.comp_apply, Pi.div_apply, zero_add, perspective_zero, factor_zero,
    Real.log_one,sub_zero]
  rw [perspective_volume s hyn,Real.log_mul (pow_pos hpy _).ne' hvol.ne', Real.log_pow]
  unfold change
  field_simp
  unfold factor
  ring

theorem drift (raw : Amplify.RawVariance) (marg : Marginals) : Drift := by
  intro h hh B J ho hc hb hi t ht p q C' hex hd M hM
  have s : Sections B J := ⟨ho,hc,hb,hi⟩
  apply optimized _ hh (hb t ht).cov_posDef M hM
  intro N hN a
  dsimp only
  intro hk
  have hs := (s.perspective_sections t a).test (domain_zero ht a) hh raw marg
    (perspective_expansion s ht hex a) hk N hN (perspective_deriv s ht hd a N)
  simpa only [perspective_zero] using hs

end DriftProof

end Stationary
