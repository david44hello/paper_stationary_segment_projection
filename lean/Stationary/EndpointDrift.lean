-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.Normalize
public import Segments.Residual
public import Stationary.Loss

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
namespace Stationary.Endpoint

variable {h : ℕ}

variable {K : Set (Vec h)} {p t : ℝ}

theorem segment_zero (K : Set (Vec h)) (e : Vec h) : addSegment K e 0 = K := by
  ext x
  simp [addSegment]

theorem body_add (hK : Body K) (e : Vec h) (ht : 0 ≤ t) : Body (addSegment K e t) := by
  apply segmentBody hK.compact hK.convex hK.symm
  exact hK.full.mono (interior_mono fun x hx =>
    ⟨x, hx, 0, ⟨neg_nonpos.mpr ht, ht⟩, by simp⟩)

theorem interpolation (hK : Body K) (e : Vec h) :
    Interpolates (addSegment K e) (Ioi 0) := by
  rintro s _ t _ _ ⟨v,hv,u,⟨hu,hu'⟩,rfl⟩ _ ⟨w,hw,z,⟨hz,hz'⟩,rfl⟩ a b ha hb hab
  refine ⟨a • v + b • w, hK.convex hv hw ha hb hab, a*u+b*z, ⟨?_,?_⟩, ?_⟩
  · simpa only [mul_neg, neg_add] using
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hz hb)
  · exact add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hz' hb)
  · rw [smul_add, smul_add, add_smul, smul_smul, smul_smul, add_add_add_comm]

/-- The affine volume law gives the two coefficients in Drift. -/
theorem expansion_log {v : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hp : 0 < p) (ht : 0 < t)
    (hv : ∀ s, 0 ≤ s → v s = c * (p+s)) :
    Expansion (fun s => Real.log (v s)) t (1/(p+t)) (-(1/(p+t))^2) := by
  let a := 1 / (p+t)
  have ha : 0 < a := by unfold a; positivity
  have hlim : Tendsto (fun y : ℝ => |y| * a^3 / (1 - |-a*y|)) (𝓝 0) (𝓝 0) := by
    have hd : (1 : ℝ) - |-a*0| ≠ 0 := by simp
    have hcont : ContinuousAt (fun y : ℝ => |y| * a^3 / (1 - |-a*y|)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hd
    simpa using hcont.tendsto
  unfold Expansion
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hlim.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ => abs_nonneg _) ?_
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, |-a*y| < 1 :=
    (show ContinuousAt (fun y : ℝ => |-a*y|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ y : ℝ in 𝓝 0, 0 < t+y :=
    (show ContinuousAt (fun y : ℝ => t+y) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using ht))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hty hne
  change y ≠ 0 at hne
  have he : Real.log (v (t+y)) - Real.log (v t) = Real.log (1 - -a*y) := by
    rw [hv _ hty.le, hv _ ht.le, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    unfold a
    field_simp
    ring
  have H := Real.abs_log_sub_add_sum_range_le hy 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one] at H
  rw [Function.comp_apply, he, abs_div, abs_of_nonneg (sq_nonneg y)]
  refine le_trans (div_le_div_of_nonneg_right (b := |-a*y|^3 / (1-|-a*y|))
    ?_ (sq_nonneg y)) ?_
  · change |Real.log (1 - -a*y) - a*y - -a^2*y^2/2| ≤ _
    convert H using 2
    norm_num
    ring
  · rw [abs_mul, abs_neg, abs_of_pos ha, mul_pow, pow_succ |y| 2, sq_abs]
    exact le_of_eq (by field_simp)

theorem variance_nonneg (hK : Body K) {f : Vec h → ℝ} (hf : Continuous f) :
    0 ≤ variance K f := by
  let m := avg K f
  have hpos := Stats.average_nonneg hK (f := fun x => (f x - m)^2) (fun _ _ => sq_nonneg _)
  have hi : IntegrableOn (fun x => f x ^ 2) K :=
    (hf.pow 2).continuousOn.integrableOn_compact hK.compact
  have hj : IntegrableOn (fun x => 2*m*f x) K :=
    ContinuousOn.integrableOn_compact hK.compact (by fun_prop)
  have hk : IntegrableOn (fun _ : Vec h => m^2) K := integrableOn_const hK.compact.measure_lt_top.ne
  have he (x : Vec h) : (f x - m)^2 = (f x^2 - 2*m*f x) + m^2 := by ring
  simp_rw [he] at hpos
  rw [Forward.avg_add (show IntegrableOn (fun x => f x^2 - 2*m*f x) K from hi.sub hj) hk,
    Forward.avg_sub hi hj, Forward.avg_mul, Forward.avg_const hK] at hpos
  unfold variance
  dsimp [m] at hpos
  linarith only [hpos]

/-- Completing a square combines the two weighted terms in Drift. -/
theorem scalar_drift {n s x y : ℝ} (hn : 1 < n) (hs : 0 < s) :
    (s*x)^2 ≤ 4*y^2/n + (x - 2*(1/s)*y/n)^2 / (-(-(1/s)^2) - (1/s)^2/n) := by
  have hn0 : 0 < n := by linarith
  have hd : 0 < n-1 := by linarith
  rw [show -(-(1/s)^2) - (1/s)^2/n = (n-1)/(s^2*n) by field_simp]
  have he : 4*y^2/n + (x - 2*(1/s)*y/n)^2 / ((n-1)/(s^2*n)) =
      (s*x)^2 + (s*x-2*y)^2/(n-1) := by field_simp; ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem moving_test (drift : Drift) (hh : 2 ≤ h) (hK : Body K) (e : Vec h)
    {c : ℝ} (hc : 0 < c) (hp : 0 < p) (ht : 0 < t)
    (hv : ∀ s, 0 ≤ s → volume.real (addSegment K e s) = c * (p+s))
    {D : Mat h} (hd : ∀ i j, HasDerivAt (fun s => cov (addSegment K e s) i j) (D i j) t)
    (M : Mat h) (hm : M.IsSymm) :
    let A := M * cov (addSegment K e t)
    ((p+t) * (M*D).trace)^2 ≤ 5.49 * (A*A).trace := by
  have H := drift (by omega : 1 ≤ h) (addSegment K e) (Ioi 0) isOpen_Ioi (convex_Ioi _)
    (fun _ hs => body_add hK e (le_of_lt hs)) (interpolation hK e) t ht _ _ D
    (expansion_log hc hp ht hv) hd M hm
  have hvar := variance_nonneg (body_add hK e ht.le) (f := quad M) (by
    unfold quad Matrix.mulVec dotProduct
    fun_prop)
  have hn : 1 < (h : ℝ) := by exact_mod_cast (show 1 < h by omega)
  refine (scalar_drift (x := (M*D).trace) (y := (M * cov (addSegment K e t)).trace)
    hn (add_pos hp ht)).trans ?_
  exact le_trans (add_le_add_left (le_add_of_nonneg_left hvar) _) H.2.2

end Stationary.Endpoint
