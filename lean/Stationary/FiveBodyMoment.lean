-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.Five
public import Stationary.FiveBodyTiling

@[expose] public section
noncomputable section

open Set Segments Matrix MeasureTheory
namespace Stationary.FiveBody

/-- Varying the vertical component also supplies the planar extension
needed to evaluate the quotient in oblique coordinates. -/
def rate (c : ℝ) := Five.planarA + c

def drift (c : ℝ) :=
  Five.block (Five.planarD + c • Five.planarH) (3*c + Five.planarA)

def raw (c b : ℝ) :=
  Five.H + b • drift c + (b^2*(3+rate c*b)) • vecMulVec (dir c) (dir c)

variable {c b : ℝ}

theorem volume_K (hc : 0 ≤ c) (hb : 0 ≤ b) :
    volume.real (K c b) = 32 * (1 + rate c * b) := by
  have he := integral_K hc hb (continuous_const (y := (1 : ℝ)))
  simp only [setIntegral_const, smul_eq_mul, mul_one, tile_volume, weight_eq hc hb] at he
  rw [he]
  norm_num [weight, Fin.sum_univ_succ, rate, Five.planarA_eq]
  ring

def term (c b : ℝ) (i j : Fin 3) (k : Fin 9) :=
  weight c b k * 8 * (((edge c b k) * (edge c b k)ᵀ) i j / 3 +
    center c b k i * center c b k j)

set_option maxHeartbeats 3000000 in
theorem sum_term (c b : ℝ) (i j : Fin 3) :
    ∑ k, term c b i j k = 32/3 * raw c b i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [term, weight, edge, center, raw, dir, rate, drift, Five.H_eq, Five.block,
      Five.planarA_eq, Five.planarD_eq, Five.planarH_eq, Fin.sum_univ_succ,
      Matrix.mul_apply, Matrix.vecMulVec_apply] <;> ring

theorem moment_K (hc : 0 ≤ c) (hb : 0 ≤ b) (i j : Fin 3) :
    (∫ x in K c b, x i * x j) = 32/3 * raw c b i j := by
  rw [integral_K hc hb (f := fun x => x i * x j) (by fun_prop), ← sum_term]
  exact Finset.sum_congr rfl fun k _ => by rw [tile_moment, weight_eq hc hb]; rfl

theorem cov_K (hc : 0 ≤ c) (hb : 0 ≤ b) :
    cov (K c b) = (1/3 : ℝ) • ((1+rate c*b)⁻¹ • raw c b) := by
  ext i j
  rw [cov, Matrix.of_apply, avg, moment_K hc hb, volume_K hc hb]
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem dir_w : dir (2/11) = Five.w := rfl

theorem volume_w (hb : 0 ≤ b) :
    volume.real (addSegment V Five.w b) = Five.vol b := by
  rw [← dir_w, ← K, volume_K (by norm_num) hb, Five.vol, Five.P_one]
  change 32*(1+Five.A*b) = _
  ring

theorem cov_w (hb : 0 ≤ b) :
    cov (addSegment V Five.w b) = (1/3 : ℝ) • Five.threeCov b :=
  cov_K (show (0 : ℝ) ≤ 2/11 by norm_num) hb

theorem iso_w (hb : 0 ≤ b) : iso (addSegment V Five.w b) = Five.lengthValue b := by
  rw [iso, volume_w hb, cov_w hb]
  rfl

theorem iso_horizontal : iso (K 0 (11/2)) = Five.J 1 := by
  rw [iso, volume_K le_rfl (by norm_num), cov_K le_rfl (by norm_num),
    Five.J_eq_quintic, Matrix.det_fin_three]
  simp only [raw, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  norm_num [Five.quintic, drift, rate, dir, Five.H_eq, Five.planarA_eq,
    Five.block, Five.planarD_eq, Five.planarH_eq]

end Stationary.FiveBody
