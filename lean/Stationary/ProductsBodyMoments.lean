-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.ProductsBodyCubic

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {n : ℕ} {V : Set (Vec n)} {w : Vec n} {b : ℝ}

/-- Raw moments are parametrized before division by volume. The common initial
volume is kept as a parameter to simplify the induction. -/
structure Pencil (V : Set (Vec n)) (w : Vec n) (v a : ℝ) (H T : Mat n) : Prop where
  body : Body V
  vol : ∀ t : ℝ, 0 ≤ t → volume.real (addSegment V w t) = v * (1 + a*t)
  mom : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin n,
    (∫ x in addSegment V w t, 3 * x i * x j) =
      v * momentTerm a (H i j) (T i j) (w i) (w j) t

def enlarge (a : ℝ) (H : Mat n) : Mat (n+1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j)
    (fun k => Fin.cases 0 (H k) j) i

@[simp] theorem enlarge_00 (a : ℝ) (H : Mat n) : enlarge a H 0 0 = a := rfl
@[simp] theorem enlarge_0s (a : ℝ) (H : Mat n) (j : Fin n) :
    enlarge a H 0 j.succ = 0 := by simp [enlarge]
@[simp] theorem enlarge_s0 (a : ℝ) (H : Mat n) (i : Fin n) :
    enlarge a H i.succ 0 = 0 := by simp [enlarge]
@[simp] theorem enlarge_ss (a : ℝ) (H : Mat n) (i j : Fin n) :
    enlarge a H i.succ j.succ = H i j := by simp [enlarge]

theorem seg_zero (V : Set (Vec n)) (w : Vec n) : addSegment V w 0 = V := by
  ext x
  simp [addSegment]

variable {v a : ℝ} {H T : Mat n}

theorem Pencil.vol_zero (h : Pencil V w v a H T) : volume.real V = v := by
  simpa [seg_zero] using h.vol 0 le_rfl

theorem Pencil.pos (h : Pencil V w v a H T) : 0 < v :=
  h.vol_zero ▸ h.body.vol_pos

theorem Pencil.volume_short (h : Pencil V w v a H T) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    volume.real (strip V w b) = 2*v * (1+(a+1)*b) := by
  have hp (z c d : ℝ) (hd : 0 ≤ d) :
      pair V w (fun _ => 1) z c d = 2*v * density a 1 a 0 0 0 0 z c d := by
    simp [pair, density, momentTerm, h.vol d hd]
    ring
  have he := integral_strip_short h.body w hb hb' continuous_const hp
  simp [momentTerm] at he
  rw [he]
  ring

theorem Pencil.embedded (h : Pencil V w v a H T) (i j : Fin (n+1)) (d : ℝ) (hd : 0 ≤ d) :
    (∫ x in addSegment V w d, 3 * pt x 0 i * pt x 0 j) =
      v * momentTerm a (enlarge 0 H i j) (enlarge 0 T i j) (pt w 0 i) (pt w 0 j) d := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [pt, h.mom d hd, momentTerm]

theorem pt_shift (x w : Vec n) (z c : ℝ) (i : Fin (n+1)) :
    pt (x + c • w) z i = pt x 0 i + (z * vertical n i + c * pt w 0 i) := by
  cases i using Fin.cases <;> simp [pt, vertical]

theorem Pencil.pair_mom (h : Pencil V w v a H T) (i j : Fin (n+1))
    (z c d : ℝ) (hd : 0 ≤ d) :
    pair V w (fun p => 3 * p i * p j) z c d =
      2*v * density a (enlarge 0 H i j) (enlarge 0 T i j) (pt w 0 i) (pt w 0 j)
        (vertical n i) (vertical n j) z c d := by
  let u (k : Fin (n+1)) := z * vertical n k + c * pt w 0 k
  have he (x : Vec n) :
      3 * pt (x + c • w) z i * pt (x + c • w) z j +
        3 * pt (x + (-c) • w) (-z) i * pt (x + (-c) • w) (-z) j =
      2 * (3 * pt x 0 i * pt x 0 j) + 6 * u i * u j := by
    simp only [pt_shift,u]
    ring
  have hc (k : Fin (n+1)) : Continuous (fun x : Vec n => pt x 0 k) := by
    cases k using Fin.cases <;> simp [pt] <;> fun_prop
  have hk := Zono.compact_segment h.body.compact w d
  have hi : IntegrableOn (fun x => 2 * (3 * pt x 0 i * pt x 0 j))
      (addSegment V w d) volume :=
    (show Continuous _ from continuous_const.mul
      ((continuous_const.mul (hc i)).mul (hc j))).continuousOn.integrableOn_compact hk
  simp only [pair, he]
  rw [integral_add hi (integrableOn_const hk.measure_lt_top.ne), integral_const_mul,
    h.embedded i j d hd, setIntegral_const, smul_eq_mul, h.vol d hd]
  unfold density u
  ring

theorem Pencil.moment_short (h : Pencil V w v a H T) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (i j : Fin (n+1)) :
    (∫ p in strip V w b, 3 * p i * p j) =
      2*v * momentTerm (a+1) (enlarge 1 H i j) (enlarge (a+3) (H+T) i j)
        (up w i) (up w j) b := by
  rw [integral_strip_short h.body w hb hb' (by fun_prop) (h.pair_mom i j)]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [up, pt, vertical]


theorem of_halving {P : ℝ → Prop} (hs : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → P b)
    (he : ∀ b : ℝ, 0 ≤ b → P (b/2) → P b) (b : ℝ) (hb : 0 ≤ b) : P b := by
  obtain ⟨k,hk⟩ := exists_nat_gt b
  induction k generalizing b with
  | zero => simp at hk; linarith
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      exact hs b hb (by simpa using hk.le)
    apply he b hb
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    rw [Nat.cast_succ] at hk
    exact ih _ (by positivity) (by linarith)

theorem double_volume (h : Body V) (w : Vec n) (hb : 0 ≤ b) :
    volume.real (addSegment V w b) + volume.real V =
      2 * volume.real (addSegment V w (b/2)) := by
  have he := Zono.shift_identity h.compact h.convex w (le_refl 0) hb
    (f := fun _ => (1 : ℝ)) continuous_const
  simpa [seg_zero, mul_comm, one_add_one_eq_two] using he

theorem double_moment (h : Body V) (w : Vec n) (hb : 0 ≤ b) (i j : Fin n) :
    (∫ x in addSegment V w b, 3 * x i * x j) + (∫ x in V, 3 * x i * x j) =
      2 * (∫ x in addSegment V w (b/2), 3 * x i * x j) +
      volume.real (addSegment V w (b/2)) * (6 * (b/2)^2 * w i * w j) := by
  have he := Zono.shift_identity h.compact h.convex w (le_refl 0) hb
    (f := fun x => 3 * x i * x j) (by fun_prop)
  simp only [seg_zero, add_zero, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [he]
  have hi := Zono.compact_segment h.compact w (b/2)
  have hint : IntegrableOn (fun x => 2 * (3 * x i * x j)) (addSegment V w (b/2)) volume := by
    apply ContinuousOn.integrableOn_compact hi
    fun_prop
  rw [← integral_const_mul, ← smul_eq_mul (volume.real _), ← setIntegral_const,
    ← integral_add hint (integrableOn_const hi.measure_lt_top.ne)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem Pencil.of_short (h : Body V)
    (hv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → volume.real (addSegment V w t) = v * (1 + a*t))
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i j : Fin n,
      (∫ x in addSegment V w t, 3 * x i * x j) =
        v * momentTerm a (H i j) (T i j) (w i) (w j) t) :
    Pencil V w v a H T := by
  have hv' : ∀ t : ℝ, 0 ≤ t → volume.real (addSegment V w t) = v * (1+a*t) := by
    apply of_halving hv
    intro t ht hhalf
    have hv0 := hv 0 le_rfl zero_le_one
    rw [seg_zero] at hv0
    have he := double_volume h w ht
    rw [hhalf,hv0] at he
    linarith
  refine ⟨h,hv',?_⟩
  apply of_halving hm
  intro t ht hhalf i j
  have hm0 := hm 0 le_rfl zero_le_one i j
  rw [seg_zero] at hm0
  have he := double_moment h w ht i j
  rw [hhalf i j, hm0, hv' _ (by positivity)] at he
  unfold momentTerm at he ⊢
  linarith

/-- Adding an interval prepends one coordinate. All cross coefficients in
the constant and linear matrices are zero. -/
theorem Pencil.cylinder (h : Pencil V w v a H T) :
    Pencil (Zono.cylinder V) (up w) (2*v) (a+1) (enlarge 1 H) (enlarge (a+3) (H+T)) :=
  Pencil.of_short (cylinder_body h.body) (fun _ => h.volume_short) (fun _ => h.moment_short)

end Stationary.Products
