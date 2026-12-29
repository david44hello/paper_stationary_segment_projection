-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetDefs

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Segments
open scoped ENNReal
namespace Stationary.Facet

variable {h : ℕ} {R : Rows h}

theorem project_lift (hR : Frame R) (x : Vec h) : R.mulVec (lift R x) = x := by
  rw [lift, Matrix.mulVec_mulVec, hR.2, Matrix.one_mulVec]

theorem sum_lift (hR : Frame R) (x : Vec h) : ∑ i, lift R x i = 0 := by
  have e : dotProduct (fun _ => (1 : ℝ)) (lift R x) = 0 := by
    rw [lift, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hR.1, zero_dotProduct]
  simpa [dotProduct] using e

theorem sq_lift (hR : Frame R) (x : Vec h) : normSq (lift R x) = normSq x := by
  unfold normSq
  rw [show dotProduct (lift R x) (lift R x) = dotProduct (R.mulVec (lift R x)) x by
        change dotProduct (lift R x) (R.transpose.mulVec x) = _
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose],
      project_lift hR]

theorem project_const (hR : Frame R) (c : ℝ) : R.mulVec (fun _ => c) = 0 := by
  have e : (fun _ : Fin (h+1) => c) = c • (fun _ => (1 : ℝ)) := by ext; simp
  rw [e, Matrix.mulVec_smul, hR.1, smul_zero]

/-- Projection together with the sum of entries determines a point. -/
theorem project_sum_inj (hR : Frame R) :
    Function.Injective (fun y : Vec (h+1) => (R.mulVec y, ∑ i, y i)) := by
  let A : Vec (h+1) →ₗ[ℝ] Vec h × ℝ :=
    { toFun := fun y => (R.mulVec y, ∑ i, y i)
      map_add' := by intros; simp [Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Matrix.mulVec_smul, Finset.mul_sum] }
  change Function.Injective A
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Vec, Module.finrank_prod])).2
  rintro ⟨x, z⟩
  refine ⟨lift R x + (fun _ => z / ((h : ℝ) + 1)), Prod.ext ?_ ?_⟩
  · change R.mulVec _ = x
    rw [Matrix.mulVec_add, project_const hR, project_lift hR, add_zero]
  · change ∑ i, (lift R x i + z / ((h : ℝ) + 1)) = z
    simp [Finset.sum_add_distrib, sum_lift hR]
    field_simp

theorem lift_project (hR : Frame R) (y : Vec (h+1)) (i : Fin (h+1)) :
    lift R (R.mulVec y) i = y i - (∑ j, y j) / ((h : ℝ) + 1) := by
  let c := (∑ j, y j) / ((h : ℝ) + 1)
  suffices lift R (R.mulVec y) = y - (fun _ => c) from congrFun this i
  apply project_sum_inj hR
  refine Prod.ext ?_ ?_
  · change R.mulVec (lift R (R.mulVec y)) = R.mulVec (y - (fun _ => c))
    rw [project_lift hR, Matrix.mulVec_sub, project_const hR, sub_zero]
  · change ∑ i, lift R (R.mulVec y) i = ∑ i, (y i - c)
    simp [Finset.sum_sub_distrib, sum_lift hR, c]
    field_simp
    ring

theorem sq_project (hR : Frame R) (y : Vec (h+1)) :
    normSq (R.mulVec y) = (∑ i, (y i)^2) - (∑ i, y i)^2 / ((h : ℝ) + 1) := by
  rw [← sq_lift hR, normSq, dotProduct]
  simp_rw [lift_project hR, ← sq, sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem lift_le_hi (R : Rows h) (x : Vec h) (i : Fin (h+1)) : lift R x i ≤ hi R x :=
  Finset.le_sup' (lift R x) (Finset.mem_univ i)

theorem lo_le_lift (R : Rows h) (x : Vec h) (i : Fin (h+1)) : lo R x ≤ lift R x i :=
  Finset.inf'_le (lift R x) (Finset.mem_univ i)

@[fun_prop] theorem cont_lift (R : Rows h) : Continuous (lift R) :=
  R.transpose.mulVecLin.continuous_of_finiteDimensional

@[fun_prop] theorem cont_hi (R : Rows h) : Continuous (hi R) :=
  Continuous.finset_sup'_apply (f := fun i x => lift R x i) _ fun i _ =>
    (continuous_apply i).comp (cont_lift R)

@[fun_prop] theorem cont_lo (R : Rows h) : Continuous (lo R) :=
  Continuous.finset_inf'_apply (f := fun i x => lift R x i) _ fun i _ =>
    (continuous_apply i).comp (cont_lift R)

@[fun_prop] theorem cont_p (R : Rows h) : Continuous (p R) := by unfold p; fun_prop

@[fun_prop] theorem cont_triple (R : Rows h) : Continuous (triple R) := by
  unfold triple C m Z normSq dotProduct
  fun_prop

theorem measurable_B0 (R : Rows h) : MeasurableSet (B0 R) :=
  (isClosed_le (cont_p R) continuous_const).measurableSet

theorem null_tie (hR : Frame R) {i j : Fin (h+1)} (hij : i ≠ j) :
    volume {x | lift R x i = lift R x j} = 0 := by
  let L : Vec h →ₗ[ℝ] ℝ :=
    { toFun := fun x => lift R x i - lift R x j
      map_add' := by intros; simp [lift, Matrix.mulVec_add]; ring
      map_smul' := by intros; simp [lift, Matrix.mulVec_smul, mul_sub] }
  have eq : {x | lift R x i = lift R x j} = (LinearMap.ker L : Set (Vec h)) := by
    ext x
    change lift R x i = lift R x j ↔ L x = 0
    exact sub_eq_zero.symm
  rw [eq]
  apply Measure.addHaar_submodule
  intro ht
  have he : R.mulVec (Pi.single i 1) ∈ LinearMap.ker L := by rw [ht]; trivial
  have hh : lift R (R.mulVec (Pi.single i 1)) i = lift R (R.mulVec (Pi.single i 1)) j :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp he)
  rw [lift_project hR, lift_project hR, sub_left_inj] at hh
  simp [hij.symm] at hh


/-- Ordered pair of distinct pins. Here d is the number of free coordinates. -/
abbrev Pins (d : ℕ) := {a : Fin (d+2) × Fin (d+2) // a.1 ≠ a.2}

variable {d : ℕ} {T : Rows (d+1)}

/-- Closed cone in the base, truncated at gauge one. -/
def sector (T : Rows (d+1)) (a : Pins d) : Set (Vec (d+1)) :=
  {x ∈ B0 T | hi T x = lift T x a.val.1 ∧ lo T x = lift T x a.val.2}

theorem measurable_sector (T : Rows (d+1)) (a : Pins d) : MeasurableSet (sector T a) :=
  (measurable_B0 T).inter <|
    (isClosed_eq (cont_hi T) ((continuous_apply _).comp (cont_lift T))).measurableSet.inter
    (isClosed_eq (cont_lo T) ((continuous_apply _).comp (cont_lift T))).measurableSet

theorem cover (T : Rows (d+1)) : B0 T = ⋃ a, sector T a := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i, _, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (lift T x)
    obtain ⟨j, _, lo'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (lift T x)
    by_cases hij : i = j
    · subst j
      obtain ⟨k, hk⟩ := exists_ne i
      refine ⟨⟨(i,k), hk.symm⟩, hx, hi', le_antisymm (lo_le_lift T x k) ?_⟩
      exact (lift_le_hi T x k).trans_eq (hi'.trans lo'.symm)
    · exact ⟨⟨(i,j), hij⟩, hx, hi', lo'⟩
  · rintro ⟨_, hx, _⟩
    exact hx

theorem separate (hT : Frame T) :
    Pairwise (fun a b => AEDisjoint volume (sector T a) (sector T b)) := by
  intro a b hab
  by_cases hf : a.val.1 = b.val.1
  · have hs : a.val.2 ≠ b.val.2 := fun e => hab (Subtype.ext (Prod.ext hf e))
    exact measure_mono_null (fun _ hx => hx.1.2.2.symm.trans hx.2.2.2) (null_tie hT hs)
  · exact measure_mono_null (fun _ hx => hx.1.2.1.symm.trans hx.2.2.1) (null_tie hT hf)

end Stationary.Facet
