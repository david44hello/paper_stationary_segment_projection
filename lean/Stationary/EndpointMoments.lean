-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.EndpointDrift

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments Segments.Chord
namespace Stationary.Endpoint

variable {h : ℕ}

/-- Chord data at the endpoint, allowing degenerate fibers. -/
structure Profile (K : Set (Vec (h+1))) (B : Set (Vec h)) (m r : Vec h → ℝ) : Prop where
  body : Body K
  data : Data B m r 0
  band_eq : ∀ t : ℝ, 0 ≤ t →
    addSegment K (vertical h) t = band B m (fun x => r x + t)

variable {K : Set (Vec (h+1))} {B : Set (Vec h)} {m r : Vec h → ℝ}

theorem profile (hK : Body K) : ∃ m r, Profile K (base K) m r := by
  obtain ⟨m,u,hd,he,_⟩ := exists_data K 1 hK.compact hK.convex hK.symm one_pos
    (body_add hK (vertical h) zero_le_one).full
  refine ⟨m, fun x => u x - 1, hK, ?_, fun t ht => ?_⟩
  · refine ⟨hd.body, fun x hx => sub_nonneg.mpr (hd.width x hx),
      (hd.plus.add_const (-1)).congr ?_, (hd.minus.add_const (-1)).congr ?_,
      fun x hx => by rw [hd.even x hx], hd.odd, hd.measurable_m,
      hd.measurable_r.sub measurable_const, ?_⟩
    · intro x _
      dsimp
      ring
    · intro x _
      dsimp
      ring
    · obtain ⟨C,hC⟩ := hd.bounded
      refine ⟨C+1, fun x hx => ⟨(hC x hx).1.trans (by linarith), ?_⟩⟩
      simpa using (abs_sub (u x) 1).trans (add_le_add (hC x hx).2 (abs_one.le))
  · rw [he t ht]
    congr 1
    funext x
    ring

namespace Profile

variable (H : Profile K B m r)
include H

theorem volume_eq {t : ℝ} (ht : 0 ≤ t) :
    volume.real (addSegment K (vertical h) t) = 2 * volume.real B * (avg B r + t) := by
  have hk := body_add H.body (vertical h) ht
  rw [H.band_eq t ht] at hk ⊢
  have hr : IntegrableOn r B := Forward.int_data H.data (fun _ _ u => u) (by fun_prop)
  rw [volume_band H.data.body.compact.measurableSet hk.compact.measurableSet
    hk.compact.measure_lt_top (fun x hx => add_nonneg (H.data.width x hx) ht), integral_const_mul,
    integral_add hr (integrableOn_const H.data.body.compact.measure_lt_top.ne), setIntegral_const,
    smul_eq_mul, avg]
  field_simp [H.data.body.vol_pos.ne']

theorem width_eq : volume.real K / (2 * volume.real B) = avg B r := by
  have he := H.volume_eq le_rfl
  rw [segment_zero, add_zero] at he
  rw [he, mul_div_cancel_left₀ _ (mul_pos two_pos H.data.body.vol_pos).ne']

theorem width_pos : 0 < avg B r := by
  rw [← H.width_eq]
  exact div_pos H.body.vol_pos (mul_pos two_pos H.data.body.vol_pos)

end Profile

/-- The second moments of the two endpoints averaged over the uniform base. -/
def ends (B : Set (Vec h)) (m r : Vec h → ℝ) : Mat (h+1) :=
  Matrix.of fun i j => avg B (fun x =>
    (Fin.cons (m x) x : Vec (h+1)) i * (Fin.cons (m x) x : Vec (h+1)) j +
      (if i = 0 ∧ j = 0 then 1 else 0) * r x^2)

theorem ends_symm (B : Set (Vec h)) (m r : Vec h → ℝ) : (ends B m r).IsSymm := by
  ext i j
  simp only [ends, Matrix.transpose_apply, Matrix.of_apply, and_comm]
  congr 1
  funext x
  rw [mul_comm ((Fin.cons (m x) x : Vec (h+1)) j)]

theorem ends_nonneg (hB : Body B) (m r : Vec h → ℝ) : 0 ≤ ends B m r 0 0 := by
  apply Stats.average_nonneg hB
  intro x _
  simp only [Fin.cons_zero, and_self, ite_true, one_mul, ← sq]
  positivity

theorem ends_tail (B : Set (Vec h)) (m r : Vec h → ℝ) (i j : Fin h) :
    ends B m r i.succ j.succ = cov B i j := by
  simp [ends, cov]

theorem center_continuous (i : Fin (h+1)) :
    Continuous (fun p : Vec h × ℝ × ℝ => (Fin.cons p.2.1 p.1 : Vec (h+1)) i) := by
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop

namespace Profile
variable (H : Profile K B m r)
include H

theorem moment {t : ℝ} (ht : 0 ≤ t) (i j : Fin (h+1)) :
    (avg B r + t) * cov (addSegment K (vertical h) t) i j =
      avg B (fun x => (r x + t) *
        ((Fin.cons (m x) x : Vec (h+1)) i * (Fin.cons (m x) x : Vec (h+1)) j +
          (if i = 0 ∧ j = 0 then 1 else 0) * (r x + t)^2 / 3)) := by
  have hk := body_add H.body (vertical h) ht
  have hi : IntegrableOn (fun z : Vec (h+1) => z i * z j) (addSegment K (vertical h) t) :=
    ContinuousOn.integrableOn_compact hk.compact (by fun_prop)
  rw [cov, Matrix.of_apply]
  conv_lhs => rhs; rw [avg, H.volume_eq ht]
  rw [H.band_eq t ht] at hk hi ⊢
  rw [integral_band_mul H.data.body.compact.measurableSet hk.compact.measurableSet
    (fun x hx => add_nonneg (H.data.width x hx) ht) i j hi]
  simp_rw [mul_assoc (2:ℝ)]
  rw [integral_const_mul]
  conv_rhs => rw [avg]
  have hs := add_pos_of_pos_of_nonneg H.width_pos ht
  have he (u : ℝ) : (avg B r + t) * (2 * u / (2 * (volume.real B * (avg B r + t)))) =
      u / volume.real B := by field_simp
  exact he _

theorem horizontal (hi : cov K = 1) (i j : Fin h) :
    avg B (fun x => Stats.R B r x * (x i * x j)) = if i = j then 1 else 0 := by
  have he := H.moment le_rfl i.succ j.succ
  simp [segment_zero, hi, Matrix.one_apply] at he
  simp only [Stats.R, div_mul_eq_mul_div]
  rw [avg, integral_div, div_right_comm]
  exact (div_eq_iff H.width_pos.ne').mpr (by rw [mul_comm, mul_ite, mul_one, mul_zero]; exact he.symm)

theorem cov_poly (hi : cov K = 1) {t : ℝ} (ht : 0 ≤ t) (i j : Fin (h+1)) :
    (avg B r + t) * cov (addSegment K (vertical h) t) i j =
      avg B r * (1 : Mat (h+1)) i j + t * ends B m r i j +
        (if i = 0 ∧ j = 0 then 1 else 0) * (t^2 * avg B r + t^3/3) := by
  let d : ℝ := if i = 0 ∧ j = 0 then 1 else 0
  let c := fun x : Vec h =>
    (Fin.cons (m x) x : Vec (h+1)) i * (Fin.cons (m x) x : Vec (h+1)) j
  let f := fun x => r x * (c x + d*r x^2/3)
  let g := fun x => c x + d*r x^2
  have hf : IntegrableOn f B :=
    Forward.int_data H.data (fun x a u => u *
      ((Fin.cons a x : Vec (h+1)) i * (Fin.cons a x : Vec (h+1)) j + d*u^2/3))
      (continuous_snd.snd.mul (((center_continuous i).mul (center_continuous j)).add
        (by fun_prop)))
  have hg : IntegrableOn g B :=
    Forward.int_data H.data (fun x a u =>
      (Fin.cons a x : Vec (h+1)) i * (Fin.cons a x : Vec (h+1)) j + d*u^2)
      (((center_continuous i).mul (center_continuous j)).add (by fun_prop))
  have hr : IntegrableOn r B := Forward.int_data H.data (fun _ _ u => u) (by fun_prop)
  have htg : IntegrableOn (fun x => t*g x) B := Integrable.const_mul hg _
  have htr : IntegrableOn (fun x => (d*t^2)*r x) B := Integrable.const_mul hr _
  have hfg : IntegrableOn (fun x => f x + t*g x) B := hf.add htg
  have hfgr : IntegrableOn (fun x => f x + t*g x + (d*t^2)*r x) B := hfg.add htr
  have h0 : avg B r * (1 : Mat (h+1)) i j = avg B f := by
    simpa only [add_zero, segment_zero, hi] using H.moment le_rfl i j
  have hex (x : Vec h) :
      (r x+t) * (c x+d*(r x+t)^2/3) =
        f x + t*g x + (d*t^2)*r x + d*t^3/3 := by
    unfold f g
    ring
  rw [H.moment ht, h0]
  change avg B (fun x => (r x+t) * (c x+d*(r x+t)^2/3)) =
    avg B f + t * avg B g + d * _
  simp_rw [hex]
  rw [Forward.avg_add hfgr (integrableOn_const H.data.body.compact.measure_lt_top.ne),
    Forward.avg_add hfg htr, Forward.avg_add hf htg, Forward.avg_mul, Forward.avg_mul,
    Forward.avg_const H.data.body]
  ring

end Profile
end Stationary.Endpoint
