-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Definitions

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Peak

def base (h : ℕ) (a t : ℝ) := 1 - a*t/h

def value (h : ℕ) (a b d t : ℝ) :=
  base h a t ^ h * (1 + b*t^2 + d*t^3)

def U (h : ℕ) (a b d : ℝ) := 3*d - a*b - 2*a*b/h
def V (h : ℕ) (a d : ℝ) := -a*d*(1+3/h)

def cubic (h : ℕ) (a b d t : ℝ) :=
  -a + 2*b*t + U h a b d * t^2 + V h a d * t^3

variable {h : ℕ} {a b d L : ℝ}

theorem derivative (hh : 0 < h) (a b d t : ℝ) :
    HasDerivAt (value h a b d) (base h a t^(h-1) * cubic h a b d t) t := by
  have ht := hasDerivAt_id' t
  have h0 : HasDerivAt (base h a) (-a/h) t := by
    have hm := ((ht.const_mul a).div_const (h:ℝ)).const_sub 1
    rw [mul_one,neg_div] at *
    exact hm
  have hy := (((ht.fun_pow 2).const_mul b).const_add 1).add ((ht.fun_pow 3).const_mul d)
  convert (h0.fun_pow h).mul hy using 1
  · rfl
  rw [show base h a t ^ h = base h a t ^ (h-1) * base h a t by
    rw [← pow_succ,Nat.sub_add_cancel hh]]
  unfold cubic U V base
  have hp : (0:ℝ) < h := by positivity
  norm_num
  field_simp
  ring

theorem decompose {x y : ℝ} (hx : cubic h a b d x = 0) (hy : cubic h a b d y = 0)
    (hxy : x < y) (t : ℝ) :
    cubic h a b d t = (t-x)*(t-y)*(U h a b d + V h a d*(t+x+y)) := by
  have hz : 2*b + U h a b d*(x+y) + V h a d*(x^2+x*y+y^2) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hxy.ne)
    unfold cubic at hx hy
    linear_combination hx - hy
  unfold cubic at hx ⊢
  linear_combination hx + (t-x) * hz

/-- Two changes of sign of the cubic determine all stationary points on
the whole permitted interval. The value at 2 rules out the left endpoint. -/
theorem find_peak (hh : 0 < h) (hL : 2 < L) (ha : 0 < a)
    (hb : ∀ t ∈ Icc (0:ℝ) L, 0 < base h a t)
    (hU : U h a b d + 3 * |V h a d| * L < 0)
    (hl : 0 < cubic h a b d 1.994) (hr : cubic h a b d 1.9955 < 0)
    (htwo : 1 < value h a b d 2) :
    ∃ t ∈ Ioo (1.994:ℝ) 1.9955, t < L ∧ 1 < value h a b d t ∧
      ∀ u ∈ Icc (0:ℝ) L, u ≠ t → value h a b d u < value h a b d t := by
  have hzero : cubic h a b d 0 < 0 := by simp [cubic,ha]
  have hc : Continuous (cubic h a b d) := by unfold cubic; fun_prop
  have hv : Continuous (value h a b d) := by unfold value base; fun_prop
  obtain ⟨x,hx,h1⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1.994)
    hc.continuousOn (show 0 ∈ Ioo _ _ from ⟨hzero,hl⟩)
  obtain ⟨y,hy,h2⟩ := intermediate_value_Ioo' (by norm_num : (1.994:ℝ) ≤ 1.9955)
    hc.continuousOn (show 0 ∈ Ioo _ _ from ⟨hr,hl⟩)
  have hxy := hx.2.trans hy.1
  have hy2 : y < 2 := by linarith [hy.2]
  have hyL := hy2.trans hL
  have hxL := hxy.trans hyL
  have hy0 := hx.1.trans hxy
  have hn (u : ℝ) (hu : u ∈ Icc 0 L) : U h a b d + V h a d*(u+x+y) < 0 := by
    have hle := mul_le_mul (le_abs_self (V h a d)) (show u+x+y ≤ 3*L by linarith [hu.2])
      (show 0 ≤ u+x+y by linarith [hu.1,hx.1]) (abs_nonneg _)
    linarith only [hU,hle]
  have hder (u : ℝ) : deriv (value h a b d) u =
      base h a u ^ (h-1) * ((u-x)*(u-y)*(U h a b d + V h a d*(u+x+y))) := by
    rw [(derivative hh a b d u).deriv, decompose h1 h2 hxy]
  have left : StrictAntiOn (value h a b d) (Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hv.continuousOn
    rw [interior_Icc]
    intro u hu
    have hu' : u ∈ Icc 0 L := ⟨hu.1.le,(hu.2.trans hxL).le⟩
    rw [hder]
    exact mul_neg_of_pos_of_neg (pow_pos (hb u hu') _) (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr hu.2) (sub_neg.mpr (hu.2.trans hxy))) (hn u hu'))
  have middle : StrictMonoOn (value h a b d) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hv.continuousOn
    rw [interior_Icc]
    intro u hu
    have hu' : u ∈ Icc 0 L := ⟨(hx.1.trans hu.1).le,(hu.2.trans hyL).le⟩
    rw [hder]
    exact mul_pos (pow_pos (hb u hu') _) (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (sub_neg.mpr hu.2)) (hn u hu'))
  have right : StrictAntiOn (value h a b d) (Icc y L) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hv.continuousOn
    rw [interior_Icc]
    intro u hu
    have hu' : u ∈ Icc 0 L := ⟨(hy0.trans hu.1).le,hu.2.le⟩
    rw [hder]
    exact mul_neg_of_pos_of_neg (pow_pos (hb u hu') _) (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (hxy.trans hu.1)) (sub_pos.mpr hu.1)) (hn u hu'))
  have hm := htwo.trans (right (left_mem_Icc.mpr hyL.le) ⟨hy2.le,hL.le⟩ hy2)
  refine ⟨y,hy,hyL,hm,?_⟩
  intro u hu hne
  rcases le_or_gt u x with h | h
  · have h0 := left.antitoneOn (left_mem_Icc.mpr hx.1.le) ⟨hu.1,h⟩ hu.1
    have hz (n : ℕ) : value n a b d 0 = 1 := by simp [value,base]
    rw [hz] at h0
    exact h0.trans_lt hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact middle ⟨h.le,hlt.le⟩ (right_mem_Icc.mpr hxy.le) hlt
  exact right (left_mem_Icc.mpr hyL.le) ⟨hgt.le,hu.2⟩ hgt

end Peak

end Stationary
