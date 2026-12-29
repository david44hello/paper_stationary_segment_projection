-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Peak

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Peak

def last (P : ℕ → ℝ) (h : ℕ) := Real.sqrt ((h:ℝ)+1) / P h

variable {a b d P : ℕ → ℝ} {β p : ℝ}

theorem last_top (hp : 0 < p) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (last P) atTop atTop := by
  unfold last
  simp only [div_eq_mul_inv]
  exact Tendsto.atTop_mul_pos (inv_pos.mpr hp) (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)) (hP.inv₀ hp.ne')

theorem last_div (hp : 0 < p) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun h : ℕ => last P h / h) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun h : ℕ => 1 + 1/(h:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht |>.const_add 1
  have h₂ : Tendsto (fun h : ℕ => Real.sqrt ((h:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ ht)
  apply ((h₁.div hP hp.ne').div_atTop h₂).congr'
  filter_upwards [eventually_gt_atTop 0, hP.eventually_ne hp.ne'] with h hh hn
  dsimp [last]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (h:ℝ)+1)
  field_simp
  linarith

theorem d_zero (hd : Tendsto (fun h : ℕ => Real.sqrt ((h:ℝ)+1) * d h) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  have h₂ : Tendsto (fun h : ℕ => Real.sqrt ((h:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply (hd.div_atTop h₂).congr'
  exact Eventually.of_forall fun h => mul_div_cancel_left₀ _ (by positivity)

theorem coefficients (ha : Tendsto a atTop (𝓝 β)) (hb : Tendsto b atTop (𝓝 1))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun h => U h (a h) (b h) (d h)) atTop (𝓝 (-β)) ∧
    Tendsto (fun h => V h (a h) (d h)) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · simpa only [U,mul_zero, mul_one, zero_sub,sub_zero] using
      ((hd.const_mul 3).sub (ha.mul hb)).sub (((ha.const_mul 2).mul hb).div_atTop ht)
  · simpa only [V,mul_zero, zero_mul] using (ha.neg.mul hd).mul
      (((tendsto_const_nhds (x := (3:ℝ))).div_atTop ht).const_add 1)

theorem cubic_limit (ha : Tendsto a atTop (𝓝 β)) (hb : Tendsto b atTop (𝓝 1))
    (hd : Tendsto d atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun h => cubic h (a h) (b h) (d h) t) atTop (𝓝 (-β + 2*t + -β*t^2)) := by
  obtain ⟨hu,hv⟩ := coefficients ha hb hd
  simpa only [cubic,mul_one,zero_mul,add_zero] using
    ((ha.neg.add ((hb.const_mul 2).mul_const t)).add (hu.mul_const (t^2))).add (hv.mul_const (t^3))

theorem last_cubic (ha : Tendsto a atTop (𝓝 β)) (hp : 0 < p) (hP : Tendsto P atTop (𝓝 p))
    (hd : Tendsto (fun h : ℕ => Real.sqrt ((h:ℝ)+1)*d h) atTop (𝓝 0)) :
    Tendsto (fun h => V h (a h) (d h) * last P h) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv := ((ha.neg.mul hd).mul
    (((tendsto_const_nhds (x := (3:ℝ))).div_atTop ht).const_add 1)).div hP hp.ne'
  simp only [mul_zero,zero_mul,zero_div] at hv
  apply hv.congr'
  filter_upwards with h
  dsimp [V,last]
  ring

theorem value_limit (ha : Tendsto a atTop (𝓝 β)) (hb : Tendsto b atTop (𝓝 1))
    (hd : Tendsto d atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun h => value h (a h) (b h) (d h) t) atTop
      (𝓝 (Real.exp (-β*t) * (1+t^2))) := by
  let g := fun h : ℕ => -(a h * t / (h:ℝ))
  have hg : Tendsto (fun h : ℕ => (h:ℝ) * g h) atTop (𝓝 (-β*t)) := by
    apply (ha.neg.mul_const t).congr'
    filter_upwards [eventually_gt_atTop 0] with h hh
    dsimp [g]
    field_simp
  have he := Real.tendsto_one_add_pow_exp_of_tendsto hg
  have hv := ((hb.mul_const (t^2)).const_add 1).add (hd.mul_const (t^3))
  rw [one_mul,zero_mul,add_zero] at hv
  exact he.mul hv

theorem exists_peak (hl : 0.80122 < β) (hu : β < 0.80124)
    (he : Real.exp (2*0.80124) < 4.966) (hp : 0 < p) (hP : Tendsto P atTop (𝓝 p))
    (ha : Tendsto a atTop (𝓝 β)) (hb : Tendsto b atTop (𝓝 1))
    (hd : Tendsto (fun h : ℕ => Real.sqrt ((h:ℝ)+1)*d h) atTop (𝓝 0)) :
    ∀ᶠ h in atTop, ∃ t ∈ Ioo (1.994 : ℝ) 1.9955, t < last P h ∧
      1 < value h (a h) (b h) (d h) t ∧
      ∀ u ∈ Icc (0:ℝ) (last P h), u ≠ t →
        value h (a h) (b h) (d h) u < value h (a h) (b h) (d h) t := by
  have hβ : 0 < β := by linarith
  have hd0 := d_zero hd
  have ht := last_top hp hP
  have h₂ := value_limit ha hb hd0 2
  have hmin : 1 < Real.exp (-β*2) * (1+2^2) := by
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _),one_mul]
    linarith only [he, Real.exp_lt_exp.mpr (show β*2 < 2*0.80124 by linarith)]
  have hA := ha.mul (last_div hp hP)
  have hc := (coefficients ha hb hd0).1.add ((last_cubic ha hp hP hd).abs.const_mul 3)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 2),
    ha.eventually (lt_mem_nhds hβ), hA.eventually (gt_mem_nhds (by simp : β*0 < (1:ℝ))),
    hc.eventually (gt_mem_nhds (by rw [abs_zero]; linarith : -β+3*|0| < 0)),
    (cubic_limit ha hb hd0 1.994).eventually (lt_mem_nhds (by linarith : 0 < -β+2*1.994+ -β*1.994^2)),
    (cubic_limit ha hb hd0 1.9955).eventually (gt_mem_nhds (by linarith : -β+2*1.9955+ -β*1.9955^2 < 0)),
    h₂.eventually (lt_mem_nhds hmin)] with h hh hL ha' hA' hc' h₁' h₂' hm
  refine find_peak hh hL ha' ?_ ?_ h₁' h₂' hm
  · intro u hu
    rw [base, sub_pos]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu.2 ha'.le) (Nat.cast_nonneg _)) ?_
    rwa [mul_div_assoc]
  · have hpos : 0 < last P h := by linarith
    rwa [mul_assoc, ← abs_of_pos hpos, ← abs_mul]

end Peak

end Stationary
