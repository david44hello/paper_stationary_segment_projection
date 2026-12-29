-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetGeometry

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

variable {d : ℕ} {T : Rows (d+1)}

/-- Put signs in the first two slots, then move them to the specified pins. -/
def orderPins (a : Pins d) : Equiv.Perm (Fin (d+2)) :=
  let e := Equiv.swap 0 a.val.1
  e.trans (Equiv.swap (e (Fin.succ 0)) a.val.2)

@[simp] theorem orderPins_first (a : Pins d) : orderPins a 0 = a.val.1 := by
  let e := Equiv.swap 0 a.val.1
  have h : e 0 = a.val.1 := Equiv.swap_apply_left _ _
  change Equiv.swap (e (Fin.succ 0)) a.val.2 (e 0) = _
  rw [h, Equiv.swap_apply_of_ne_of_ne _ a.property]
  rw [← h, e.injective.ne_iff]
  exact (Fin.succ_ne_zero _).symm

@[simp] theorem orderPins_second (a : Pins d) : orderPins a (Fin.succ 0) = a.val.2 := by
  simp [orderPins]

def pin (a : Pins d) (v : ℝ × Vec d) : Vec (d+2) :=
  fun i => Fin.cons (α := fun _ => ℝ) v.1 (Fin.cons (α := fun _ => ℝ) (-v.1) v.2)
    ((orderPins a).symm i)

@[simp] theorem pin_first (a : Pins d) (v : ℝ × Vec d) : pin a v a.val.1 = v.1 := by
  have e := (orderPins a).symm_apply_apply 0
  rw [orderPins_first] at e
  simp [pin, e]

@[simp] theorem pin_second (a : Pins d) (v : ℝ × Vec d) : pin a v a.val.2 = -v.1 := by
  have e := (orderPins a).symm_apply_apply (Fin.succ 0)
  rw [orderPins_second] at e
  simp [pin, e]

@[simp] theorem pin_free (a : Pins d) (v : ℝ × Vec d) (i : Fin d) :
    pin a v (orderPins a i.succ.succ) = v.2 i := by
  simp [pin]

theorem pin_cases (a : Pins d) (i : Fin (d+2)) :
    i = a.val.1 ∨ i = a.val.2 ∨ ∃ j : Fin d, i = orderPins a j.succ.succ := by
  obtain ⟨j, rfl⟩ := (orderPins a).surjective i
  cases j using Fin.cases with
  | zero => exact .inl (orderPins_first _)
  | succ j =>
    cases j using Fin.cases with
    | zero => exact .inr (.inl (orderPins_second _))
    | succ k => exact .inr (.inr ⟨k, rfl⟩)

theorem sum_pin (a : Pins d) (v : ℝ × Vec d) :
    ∑ i, pin a v i = ∑ i, v.2 i := by
  rw [← Equiv.sum_comp (orderPins a) (pin a v), Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [orderPins_first, orderPins_second, pin_first, pin_second, pin_free, add_neg_cancel_left]

theorem sum_sq_pin (a : Pins d) (v : ℝ × Vec d) :
    ∑ i, (pin a v i)^2 = (∑ i, (v.2 i)^2) + 2 * v.1^2 := by
  rw [← Equiv.sum_comp (orderPins a) (fun i => (pin a v i)^2),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [orderPins_first, orderPins_second, pin_first, pin_second, pin_free]
  ring

def pinLinear (a : Pins d) : (ℝ × Vec d) →ₗ[ℝ] Vec (d+2) where
  toFun := pin a
  map_add' := by
    intro v w
    ext i
    rcases pin_cases a i with rfl|rfl|⟨j, rfl⟩ <;> simp [add_comm]
  map_smul' := by
    intro t v
    ext i
    rcases pin_cases a i with rfl|rfl|⟨j, rfl⟩ <;> simp

def chart (T : Rows (d+1)) (a : Pins d) : (ℝ × Vec d) →ₗ[ℝ] Vec (d+1) :=
  T.mulVecLin.comp (pinLinear a)

theorem lift_chart (hT : Frame T) (a : Pins d) (v : ℝ × Vec d) (i : Fin (d+2)) :
    lift T (chart T a v) i =
      pin a v i - (∑ j, v.2 j) / (((d+1 : ℕ) : ℝ) + 1) := by
  change lift T (T.mulVec (pin a v)) i = _
  rw [lift_project hT, sum_pin]

theorem chart_bijective (hT : Frame T) (a : Pins d) : Function.Bijective (chart T a) := by
  suffices hi : Function.Injective (chart T a) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Vec, Module.finrank_prod, add_comm])).mp hi⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hh (i : Fin (d+2)) := lift_chart hT a v i
  have he : lift T (chart T a v) = 0 := by rw [hv, lift, Matrix.mulVec_zero]
  simp only [he, Pi.zero_apply] at hh
  have hp := hh a.val.1
  have hn := hh a.val.2
  rw [pin_first] at hp
  rw [pin_second] at hn
  apply Prod.ext
  · change v.1 = 0
    linarith
  · ext i
    change v.2 i = 0
    have hf := hh (orderPins a i.succ.succ)
    rw [pin_free] at hf
    linarith

/-- Slices at radius r are exactly r times the d-dimensional cube. -/
def cone (d : ℕ) : Set (ℝ × Vec d) :=
  {v | v.1 ∈ Icc 0 1 ∧ ∀ i, v.2 i ∈ Icc (-v.1) v.1}

theorem measurable_cone (d : ℕ) : MeasurableSet (cone d) := by
  have hf : MeasurableSet {v : ℝ × Vec d | v.1 ∈ Icc 0 1} := measurable_fst measurableSet_Icc
  suffices hg : MeasurableSet {v : ℝ × Vec d | ∀ i, v.2 i ∈ Icc (-v.1) v.1} from hf.inter hg
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hi : Measurable (fun v : ℝ × Vec d => v.2 i) := by fun_prop
  exact (measurableSet_le measurable_fst.neg hi).inter (measurableSet_le hi measurable_fst)

theorem extremes_chart (hT : Frame T) (a : Pins d) {v : ℝ × Vec d} (hv : v ∈ cone d) :
    hi T (chart T a v) = lift T (chart T a v) a.val.1 ∧
    lo T (chart T a v) = lift T (chart T a v) a.val.2 := by
  have hb (i : Fin (d+2)) : pin a v i ∈ Icc (-v.1) v.1 := by
    have hr := hv.1.1
    rcases pin_cases a i with rfl|rfl|⟨j,rfl⟩
    · rw [pin_first]; exact ⟨by linarith, le_rfl⟩
    · rw [pin_second]; exact ⟨le_rfl, by linarith⟩
    · rw [pin_free]; exact hv.2 j
  constructor
  · apply le_antisymm _ (lift_le_hi _ _ _)
    apply Finset.sup'_le
    intro i _
    rw [lift_chart hT, lift_chart hT, pin_first]
    exact sub_le_sub (hb i).2 le_rfl
  · apply le_antisymm (lo_le_lift _ _ _) _
    apply Finset.le_inf'
    intro i _
    rw [lift_chart hT, lift_chart hT, pin_second]
    exact sub_le_sub (hb i).1 le_rfl


theorem p_chart (hT : Frame T) (a : Pins d) {v : ℝ × Vec d} (hv : v ∈ cone d) :
    p T (chart T a v) = v.1 := by
  obtain ⟨hi', lo'⟩ := extremes_chart hT a hv
  rw [p, hi', lo', lift_chart hT, lift_chart hT, pin_first, pin_second]
  ring

theorem m_chart (hT : Frame T) (a : Pins d) {v : ℝ × Vec d} (hv : v ∈ cone d) :
    m T (chart T a v) = ∑ i, v.2 i := by
  obtain ⟨hi', lo'⟩ := extremes_chart hT a hv
  rw [m, hi', lo', lift_chart hT, lift_chart hT, pin_first, pin_second]
  field_simp
  ring

theorem chart_preimage (hT : Frame T) (a : Pins d) :
    chart T a ⁻¹' sector T a = cone d := by
  ext v
  constructor
  · rintro ⟨hp, hi', lo'⟩
    have hb (i : Fin (d+2)) : pin a v i ∈ Icc (-v.1) v.1 := by
      have hf := lift_le_hi T (chart T a v) i
      have hs := lo_le_lift T (chart T a v) i
      rw [hi', lift_chart hT, lift_chart hT, pin_first, sub_le_sub_iff_right] at hf
      rw [lo', lift_chart hT, lift_chart hT, pin_second, sub_le_sub_iff_right] at hs
      exact ⟨hs, hf⟩
    have h₀ := (hb a.val.1).1
    rw [pin_first] at h₀
    refine ⟨⟨by linarith, ?_⟩, fun i => ?_⟩
    · change p T (chart T a v) ≤ 1 at hp
      rw [p, hi', lo', lift_chart hT, lift_chart hT, pin_first, pin_second] at hp
      linarith
    · simpa only [pin_free] using hb (orderPins a i.succ.succ)
  · intro hv
    exact ⟨show p T (chart T a v) ≤ 1 from (p_chart hT a hv).trans_le hv.1.2,
      extremes_chart hT a hv⟩

def radial (r : ℝ) (u : Vec d) : ℝ × Vec d := (r, r • u)

theorem radial_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {u : Vec d} (hu : u ∈ cube d) :
    radial r u ∈ cone d := by
  refine ⟨hr, fun i => ?_⟩
  change r * u i ∈ Icc (-r) r
  simpa using (show r * u i ∈ Icc (r * (-1)) (r * 1) from
    ⟨mul_le_mul_of_nonneg_left (hu.1 i) hr.1, mul_le_mul_of_nonneg_left (hu.2 i) hr.1⟩)

/-- The three statistics do not depend on the choice of pins. -/
theorem triple_chart (hT : Frame T) (a : Pins d) {e : ℝ}
    (hr : CubeCLT.radius (d+2) e ∈ Icc (0 : ℝ) 1) {u : Vec d} (hu : u ∈ cube d) :
    triple T (chart T a (radial (CubeCLT.radius (d+2) e) u)) =
    CubeCLT.boundary (d+2) e (∑ i, u i) (∑ i, (u i)^2) := by
  have hv := radial_mem hr hu
  have hn : normSq (chart T a (radial (CubeCLT.radius (d+2) e) u)) =
      ((∑ i, ((CubeCLT.radius (d+2) e) * u i)^2) + 2 * (CubeCLT.radius (d+2) e)^2) -
      (∑ i, (CubeCLT.radius (d+2) e) * u i)^2 / (((d+1 : ℕ) : ℝ) + 1) := by
    rw [chart, LinearMap.comp_apply, Matrix.mulVecLin_apply, sq_project hT]
    simp only [pinLinear, LinearMap.coe_mk, AddHom.coe_mk, sum_pin, sum_sq_pin, radial,
      Pi.smul_apply, smul_eq_mul]
  rw [triple, C, Z, p_chart hT a hv, m_chart hT a hv, hn, CubeCLT.boundary]
  simp only [radial, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
  congr 3
  ring

end Stationary.Facet
