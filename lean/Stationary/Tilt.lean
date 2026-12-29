-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Zoom

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Zoom

variable {L p c : ℝ} {v : ℝ → ℝ}

/-- A continuous remainder after subtracting the linear part. -/
theorem second_error {f : ℝ → ℝ} (hex : Expansion f 0 p (-c))
    (hc : ∀ᶠ y in 𝓝 0, ContinuousAt f y) :
    ∃ e : ℝ → ℝ, e 0 = -c/2 ∧ (∀ᶠ y in 𝓝 0, ContinuousAt e y) ∧
      ∀ y, f y - f 0 - p*y = y^2 * e y := by
  let e (y : ℝ) := (f y - f 0 - p*y - -c*y^2/2)/y^2 + -c/2
  have h0 : ContinuousAt e 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [Expansion,e] using (show Tendsto _ (𝓝[≠] (0:ℝ)) (𝓝 (0 + -c/2)) from
      Tendsto.add_const (-c/2) hex)
  refine ⟨e,by simp [e],?_,?_⟩
  · filter_upwards [hc] with y hy
    by_cases h : y = 0
    · exact h.symm ▸ h0
    unfold e
    fun_prop (disch := positivity)
  · intro y
    by_cases hy : y = 0
    · simp [hy]
    unfold e
    field_simp
    ring

def gauss (c u : ℝ) := Real.exp (-c * u^2 / 2)

def density (v : ℝ → ℝ) (p : ℝ) (N : ℕ) (u : ℝ) :=
  Amplify.tilt (p * step N) N u * v (step N * u)^N / v 0^N

theorem density_limit (hpos : ∀ᶠ y in 𝓝 0, 0 < v y)
    (hc : ∀ᶠ y in 𝓝 0, ContinuousAt v y)
    (hex : Expansion (fun y => Real.log (v y)) 0 p (-c)) :
    Controlled L (density v p) (gauss c) := by
  obtain ⟨e,he,hec,hid⟩ := second_error hex
    ((hc.and hpos).mono fun _ hy => hy.1.log hy.2.ne')
  have hlim : Controlled L (fun N u => Real.exp (u^2 * e (step N*u))) (gauss c) := by
    have hu : Controlled L (fun _ u => u^2) (fun u => u^2) := by
      refine ⟨Eventually.of_forall fun _ => by fun_prop, ⟨L^2, ?_⟩, fun _ _ => tendsto_const_nhds⟩
      refine Eventually.of_forall fun _ u hu => ?_
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 2
    have h := hu.mul (controlled_of_cont hec)
    obtain ⟨R,hR⟩ := h.bdd
    refine ⟨h.cont.mono fun _ hh => hh.rexp, ⟨Real.exp R,?_⟩,?_⟩
    · filter_upwards [hR] with N hN u hu
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hN u hu))
    · intro u hU
      simpa only [he, gauss, show u^2*(-c/2) = -c*u^2/2 by ring] using (h.lim u hU).rexp
  apply hlim.congr
  filter_upwards [shrink hpos L, eventually_gt_atTop 0] with N hN hn u hu
  have h₀ := hpos.self_of_nhds
  rw [density, Amplify.tilt]
  have ht : v (step N * u)^N = Real.exp (N * Real.log (v (step N * u))) := by
    rw [Real.exp_natCast_mul, Real.exp_log (hN u hu)]
  have ht' : v 0^N = Real.exp (N * Real.log (v 0)) := by
    rw [Real.exp_natCast_mul, Real.exp_log h₀]
  rw [ht,ht',← Real.exp_add,← Real.exp_sub]
  congr 1
  have key := hid (step N*u)
  calc
    _ = (N:ℝ) * (Real.log (v (step N*u)) - Real.log (v 0) - p*(step N*u)) := by ring
    _ = u^2 * e (step N*u) := by rw [key, mul_pow, ← mul_assoc, ← mul_assoc, step_mul hn, one_mul]

def mass (c L : ℝ) := ∫ u in window L, gauss c u

def expectation (c L : ℝ) (f : ℝ → ℝ) :=
  (∫ u in window L, gauss c u * f u) / mass c L

theorem mass_pos (c : ℝ) (hL : 0 < L) : 0 < mass c L := by
  have hi : IntegrableOn (gauss c) (window L) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by unfold gauss; fun_prop)
  have hp : 0 ≤ᵐ[volume.restrict (window L)] gauss c :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  unfold mass
  rw [setIntegral_pos_iff_support_of_nonneg_ae hp hi]
  have hs : Function.support (gauss c) = univ := by
    ext u
    simp [Function.mem_support, gauss, (Real.exp_pos _).ne']
  simp [hs,window, Real.volume_Icc, ENNReal.ofReal_pos, hL]

variable {h : ℕ} (D : ℝ → Set (Vec h))

def magnify (N : ℕ) (u : ℝ) := D (step N * u)

def mean (p L : ℝ) (N : ℕ) :=
  Amplify.expect (magnify D N) (window L) (p * step N) N

theorem mean_eq (p L : ℝ) (N : ℕ) (f : ℝ → ℝ) (hpos : 0 < volume.real (D 0)) :
    mean D p L N f =
      (∫ u in window L, density (fun y => volume.real (D y)) p N u * f u) /
      (∫ u in window L, density (fun y => volume.real (D y)) p N u) := by
  let w := Amplify.weight (magnify D N) (p * step N) N
  have he : density (fun y => volume.real (D y)) p N =
      fun u => w u / volume.real (D 0)^N := rfl
  rw [he]
  simp_rw [div_mul_eq_mul_div, integral_div]
  exact (div_div_div_cancel_right₀ (pow_ne_zero N hpos.ne') _ _).symm

theorem mean_limit {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hL : 0 < L) (hpos : 0 < volume.real (D 0))
    (hw : Controlled L (density (fun y => volume.real (D y)) p) (gauss c))
    (hg : Controlled L G g) :
    Tendsto (fun N => mean D p L N (G N)) atTop (𝓝 (expectation c L g)) := by
  simp_rw [mean_eq D _ _ _ _ hpos]
  exact (hw.mul hg).integrals.div hw.integrals (mass_pos c hL).ne'

end Zoom

end Stationary
