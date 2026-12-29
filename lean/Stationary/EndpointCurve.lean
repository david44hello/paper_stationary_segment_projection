-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.EndpointMoments

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
namespace Stationary.Endpoint

variable {h : ℕ}

/-- The last, cubic term of the raw moments is supported in the vertical entry. -/
def axis (h : ℕ) : Mat (h+1) :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Algebraic curve, differentiable entrywise at zero for `p > 0`.
For an isotropic body with the given chord profile, `Profile.curve_eq` identifies
the curve with the covariance after adding a vertical segment for `t ≥ 0`. -/
def curve (p : ℝ) (Q : Mat (h+1)) (t : ℝ) : Mat (h+1) :=
  (p+t)⁻¹ • (p • (1 : Mat (h+1)) + t • Q + (t^2*p + t^3/3) • axis h)

def velocity (p : ℝ) (Q : Mat (h+1)) (t : ℝ) : Mat (h+1) :=
  (p+t)⁻¹ • (Q + (2*t*p + t^2) • axis h - curve p Q t)

variable {p t : ℝ} {Q : Mat (h+1)}

theorem curve_zero (hp : 0 < p) (Q : Mat (h+1)) : curve p Q 0 = 1 := by
  simp [curve, ← mul_smul, hp.ne']

theorem velocity_zero (hp : 0 < p) (Q : Mat (h+1)) :
    velocity p Q 0 = p⁻¹ • (Q - 1) := by simp [velocity, curve_zero hp]

theorem curve_deriv (hs : 0 < p+t) (Q : Mat (h+1)) (i j : Fin (h+1)) :
    HasDerivAt (fun s => curve p Q s i j) (velocity p Q t i j) t := by
  let g := fun s : ℝ => p * (1 : Mat (h+1)) i j + s * Q i j +
    (s^2*p + s^3/3) * axis h i j
  have hid := hasDerivAt_id' t
  have hg : HasDerivAt g (Q i j + (2*t*p+t^2) * axis h i j) t := by
    apply (((hid.mul_const (Q i j)).const_add (p * (1 : Mat (h+1)) i j)).add
      ((((hid.fun_pow 2).mul_const p).add ((hid.fun_pow 3).div_const 3)).mul_const
        (axis h i j))).congr_deriv
    norm_num
  simp only [velocity, curve, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  apply (((hid.const_add p).inv hs.ne').mul hg).congr_deriv
  simp only [Pi.inv_apply, g]
  field_simp
  ring

theorem curve_cont (hp : 0 < p) (Q : Mat (h+1)) : ContinuousAt (curve p Q) 0 := by
  have hne : p+(0 : ℝ) ≠ 0 := by simpa using hp.ne'
  unfold curve
  fun_prop

theorem velocity_cont (hp : 0 < p) (Q : Mat (h+1)) : ContinuousAt (velocity p Q) 0 := by
  have hne : p+(0 : ℝ) ≠ 0 := by simpa using hp.ne'
  have hc := curve_cont hp Q
  unfold velocity
  fun_prop

theorem trace_cont {n : ℕ} {A : ℝ → Mat n} (ha : ContinuousAt A 0) :
    ContinuousAt (fun t => (A t).trace) 0 :=
  (continuous_id.matrix_trace (n := Fin n) (R := ℝ)).continuousAt.comp ha

variable {K : Set (Vec (h+1))} {B : Set (Vec h)} {m r : Vec h → ℝ}

namespace Profile

variable (H : Profile K B m r)
include H

theorem curve_eq (hi : cov K = 1) (ht : 0 ≤ t) :
    cov (addSegment K (vertical h) t) = curve (avg B r) (ends B m r) t := by
  ext i j
  simp only [curve, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, axis, Matrix.of_apply]
  rw [mul_comm (t^2*avg B r + t^3/3), ← H.cov_poly hi ht,
    inv_mul_cancel_left₀ (add_pos_of_pos_of_nonneg H.width_pos ht).ne']

theorem moving (drift : Drift) (hh : 1 ≤ h) (hi : cov K = 1) (ht : 0 < t)
    (M : Mat (h+1)) (hm : M.IsSymm) :
    let A := M * curve (avg B r) (ends B m r) t
    ((avg B r+t) * (M * velocity (avg B r) (ends B m r) t).trace)^2 ≤ 5.49 * (A*A).trace := by
  rw [← H.curve_eq hi ht.le]
  refine moving_test drift (by omega) H.body _ (mul_pos two_pos H.data.body.vol_pos)
    H.width_pos ht (fun _ hs => H.volume_eq hs) ?_ M hm
  intro i j
  refine (curve_deriv (add_pos H.width_pos ht) _ i j).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [H.curve_eq hi hs.le]

end Profile

/-- Jacobi's formula applied to the extension gives the actual one-sided derivative. -/
theorem Profile.log_deriv (H : Profile K B m r) (hi : cov K = 1) :
    HasDerivWithinAt (fun t => Real.log (iso (addSegment K (vertical h) t)))
      (((ends B m r - 1).trace - 2) / avg B r) (Ici 0) 0 := by
  let p := avg B r
  let Q := ends B m r
  let c := 2 * volume.real B
  have hp : 0 < p := H.width_pos
  have hc : 0 < c := mul_pos two_pos H.data.body.vol_pos
  have hd : HasDerivAt (fun t => (curve p Q t).det) (p⁻¹ * (Q-1).trace) 0 := by
    have he := hasDerivAt_det_scalar (A := curve p Q) (D := velocity p Q 0) (c := 1)
      (b := 0) (by rw [curve_zero hp, one_smul])
      (curve_deriv (by simpa using hp : 0 < p + 0) Q)
    simpa only [one_pow, one_mul, velocity_zero hp, Matrix.trace_smul, smul_eq_mul] using he
  have hv := (((hasDerivAt_id' (0 : ℝ)).const_add p).const_mul c).fun_pow 2
  have hi' := (hd.const_mul ((12 : ℝ)^(h+1))).div hv (by positivity)
  have hl := hi'.log (by simp only [Pi.div_apply, curve_zero hp, Matrix.det_one]; positivity)
  refine (hl.congr_deriv ?_).hasDerivWithinAt.congr ?_ ?_
  · change _ = ((Q-1).trace - 2) / p
    simp only [Pi.div_apply, curve_zero hp, Matrix.det_one, add_zero, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, mul_one]
    field_simp
  · intro t ht
    rw [iso, H.curve_eq hi ht, H.volume_eq ht]
    rfl
  · rw [iso, H.curve_eq hi le_rfl, H.volume_eq le_rfl]
    rfl

/-- Pass the unwhitened test to the endpoint. -/
theorem limit_test (hp : 0 < p) (M Q : Mat (h+1))
    (htest : ∀ t : ℝ, 0 < t →
      let A := M * curve p Q t
      ((p+t) * (M * velocity p Q t).trace)^2 ≤ 5.49 * (A*A).trace) :
    (M * (Q - 1)).trace ^ 2 ≤ 5.49 * (M*M).trace := by
  have hl : ContinuousAt (fun t => ((p+t) * (M * velocity p Q t).trace)^2) 0 :=
    ((continuousAt_const.add continuousAt_id).mul
      (trace_cont (continuousAt_const.mul (velocity_cont hp Q)))).pow 2
  have ha : ContinuousAt (fun t => M * curve p Q t) 0 :=
    continuousAt_const.mul (curve_cont hp Q)
  have hr : ContinuousAt (fun t => 5.49 *
      (M * curve p Q t * (M * curve p Q t)).trace) 0 :=
    continuousAt_const.mul (trace_cont (ha.mul ha))
  have H := le_of_tendsto_of_tendsto
    (hl.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (hr.tendsto.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, _ from
      (eventually_mem_nhdsWithin).mono fun t ht => htest t ht)
  simpa [curve_zero hp, velocity_zero hp, Matrix.mul_smul, Matrix.trace_smul,
    ← mul_assoc, hp.ne'] using H

/-- The estimate on the full endpoint matrix before dropping the mixed block. -/
theorem Profile.endpoint_trace (H : Profile K B m r) (drift : Drift) (hh : 1 ≤ h)
    (hi : cov K = 1) :
    ((ends B m r - 1) * (ends B m r - 1)).trace ≤ 5.49 := by
  have htest := limit_test H.width_pos (ends B m r - 1) (ends B m r)
    (fun _ ht => H.moving drift hh hi ht _ ((ends_symm B m r).sub Matrix.isSymm_one))
  by_contra! hlt
  nlinarith only [htest, mul_lt_mul_of_pos_right hlt (lt_trans (by norm_num) hlt)]

end Stationary.Endpoint
