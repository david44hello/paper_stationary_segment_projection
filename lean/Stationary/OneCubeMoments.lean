-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import Stationary.OneCubeTiles

@[expose] public section

/-!
# Second moments of a cube plus one segment

Integrate on the translated cube and each forward facet separately.
The result is a diagonal matrix plus a rank-one matrix.
-/

noncomputable section
open Set MeasureTheory Segments

namespace Stationary.One.Cube

variable {n : ℕ}

theorem first_moment (i : Fin n) : (∫ x in cube n, x i) = 0 := by
  let g := fun j : Fin n => fun t : ℝ => if j = i then t else (1 : ℝ)
  have he (x : Vec n) : x i = ∏ j, g j (x j) := by simp [g]
  have hp : (∫ x in cube n, ∏ j, g j (x j)) =
      ∏ j, ∫ t in Icc (-1 : ℝ) 1, g j t := by
    rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod _
  simp_rw [he]
  rw [hp]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [g] using Zono.one_moment)

theorem second_moment (i j : Fin n) :
    (∫ x in cube n, x i * x j) = 2 ^ n / 3 * (if i = j then 1 else 0) := by
  have h := congrArg (fun A : Mat n => A i j) (Zono.cov_cube n)
  simp only [cov, Matrix.of_apply, avg, Zono.volume_cube, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at h
  rw [(div_eq_iff (by positivity)).mp h]
  ring

theorem cube_integrable {f : Vec n → ℝ} (hf : Continuous f) :
    IntegrableOn f (cube n) volume :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

theorem integral_expand {f g u z : Vec n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) (hz : Continuous z) (a b : ℝ) :
    (∫ x in cube n, (f x + u x * a) * (g x + z x * b)) =
      (∫ x in cube n, f x * g x) + (∫ x in cube n, f x * z x) * b +
      ((∫ x in cube n, g x * u x) * a + (∫ x in cube n, u x * z x) * (a * b)) := by
  have h (x : Vec n) : (f x + u x * a) * (g x + z x * b) =
      f x * g x + f x * z x * b + (g x * u x * a + u x * z x * (a * b)) := by ring
  simp_rw [h]
  rw [integral_add, integral_add, integral_add]
  · simp only [integral_mul_const]
  all_goals apply cube_integrable; fun_prop

theorem integral_base (v : Vec n) (j k : Fin n) :
    (∫ y in cube n, (y + -v) j * (y + -v) k) =
      2 ^ n / 3 * ((if j = k then 1 else 0) + 3 * (v j * v k)) := by
  have h := integral_expand (continuous_apply j) (continuous_apply k)
    (continuous_const (y := (1 : ℝ))) (continuous_const (y := (1 : ℝ))) (-v j) (-v k)
  simp only [Pi.add_apply, Pi.neg_apply]
  simp only [one_mul, mul_one, first_moment, second_moment, setIntegral_const, smul_eq_mul,
    Zono.volume_cube] at h
  rw [h]
  ring

def fixedCoord (v : Vec n) (i j : Fin n) (y : Vec n) : ℝ :=
  Function.update y i (face (v i)) j

theorem fixedCoord_continuous (v : Vec n) (i j : Fin n) : Continuous (fixedCoord v i j) := by
  unfold fixedCoord
  by_cases h : j = i
  · simp [h]
    exact continuous_const
  · simpa [h] using (continuous_apply j : Continuous (fun x : Vec n => x j))

theorem integral_mixed (v : Vec n) (i j : Fin n) :
    (∫ y in cube n, fixedCoord v i j y * y i) = 0 := by
  by_cases h : j = i
  · simp [fixedCoord, h, integral_const_mul, first_moment]
  · simp [fixedCoord, h, second_moment]

theorem integral_fixed (v : Vec n) (i j k : Fin n) :
    (∫ y in cube n, fixedCoord v i j y * fixedCoord v i k y) =
      2 ^ n / 3 * ((if j = k then 1 else 0) + (if i = j then (if j = k then 2 else 0) else 0)) := by
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [fixedCoord, Zono.volume_cube, ← sq, face_sq]
      ring
    · simp [fixedCoord, hk, Ne.symm hk, integral_const_mul, first_moment]
  · by_cases hk : k = i
    · subst k
      simp [fixedCoord, hj, Ne.symm hj, integral_mul_const, first_moment]
    · simp [fixedCoord, hj, hk, Ne.symm hj, second_moment]

theorem integral_facet (v : Vec n) (i j k : Fin n) :
    (∫ y in cube n, tileMap v (some i) y j * tileMap v (some i) y k) =
      2 ^ n / 3 * (((if j = k then 1 else 0) + v j * v k) +
        (if i = j then (if j = k then 2 else 0) else 0)) := by
  change (∫ y in cube n, (fixedCoord v i j y + y i * v j) *
    (fixedCoord v i k y + y i * v k)) = _
  rw [integral_expand (fixedCoord_continuous v i j) (fixedCoord_continuous v i k)
    (continuous_apply i) (continuous_apply i), integral_fixed, integral_mixed, integral_mixed,
    second_moment]
  simp only [ite_true]
  ring

theorem second_body (v : Vec n) (j k : Fin n) :
    (∫ x in body v, x j * x k) =
      2 ^ n / 3 * ((if j = k then 1 + dirMass v + 2 * |v j| else 0) +
        (3 + dirMass v) * (v j * v k)) := by
  rw [integral_body v (f := fun x => x j * x k) (by fun_prop), integral_base]
  simp_rw [integral_facet]
  have hsum (a b c : ℝ) :
      (∑ i, |v i| * (c * (a + (if i = j then b else 0)))) =
        dirMass v * (c * a) + |v j| * (c * b) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, dirMass]
  rw [hsum]
  split <;> ring

/-- The normalized minor of the initial cube. -/
def baseWeight (v : Vec n) : ℝ := 1 / (1 + dirMass v)

/-- The normalized omitted-coordinate minors. -/
def weights (v : Vec n) : Vec n := fun i => |v i| / (1 + dirMass v)

theorem denom_pos (v : Vec n) : 0 < 1 + dirMass v :=
  add_pos_of_pos_of_nonneg one_pos (dirMass_nonneg v)

theorem weights_nonneg (v : Vec n) (i : Fin n) : 0 ≤ weights v i :=
  div_nonneg (abs_nonneg _) (denom_pos v).le

/-- The coordinate form of three times the covariance. -/
theorem three_cov_apply (v : Vec n) (j k : Fin n) :
    3 * cov (body v) j k = (if j = k then 1 + 2 * weights v j else 0) +
      (1 + 2 * baseWeight v) * v j * v k := by
  rw [cov, Matrix.of_apply, avg, second_body, volume_body]
  have hd := denom_pos v
  unfold weights baseWeight
  split <;> field_simp <;> ring

/-- Matrix form of the facet covariance formula in (6.2). -/
theorem three_cov (v : Vec n) :
    (3 : ℝ) • cov (body v) = Matrix.diagonal (fun j => 1 + 2 * weights v j) +
      Matrix.replicateCol Unit (fun j => (1 + 2 * baseWeight v) * v j) *
        Matrix.replicateRow Unit v := by
  ext j k
  simp [Matrix.smul_apply, three_cov_apply, Matrix.diagonal_apply, Matrix.mul_apply]

end Stationary.One.Cube
