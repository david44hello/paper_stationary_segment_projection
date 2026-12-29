-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Tilt

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace Zoom

variable {h N : ℕ} {p L c d : ℝ} {f : ℝ → ℝ} {D : ℝ → Set (Vec h)}

def second (c L : ℝ) := expectation c L fun x => x^2

theorem center_zero (hL : 0 < L) (c d : ℝ) :
    expectation c L (fun x => x * d) = 0 := by
  let g := fun x => gauss c x * (x*d)
  have hneg : (fun x => g (-x)) = fun x => -g x := by
    ext x
    simp [g,gauss]
  have ht := intervalIntegral.integral_comp_neg (a := -L) (b := L) g
  rw [hneg, intervalIntegral.integral_neg, neg_neg] at ht
  have hzero : (∫ x in -L..L, g x) = 0 := by linarith
  rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L),
    ← integral_Icc_eq_integral_Ioc] at hzero
  exact (div_eq_zero_iff.mpr (Or.inl hzero))

theorem second_scale (c d L : ℝ) :
    expectation c L (fun x => (x*d) * (x*d)) = d^2 * second c L := by
  simp only [second, expectation, ← sq, mul_pow]
  simp_rw [← mul_assoc, integral_mul_const]
  ring

theorem centered_variance {w y : ℝ → ℝ} (hw : ContinuousOn w (window L))
    (hy : ContinuousOn y (window L)) (hpos : 0 < ∫ u in window L, w u) (c r : ℝ) :
    let av := fun f : ℝ → ℝ => (∫ u in window L, w u * f u) / ∫ u in window L, w u
    av (fun u => r * (y u - c) * (r * (y u - c))) - (av (fun u => r * (y u - c)))^2 =
      r^2 * (av (fun u => y u^2) - (av y)^2) := by
  dsimp only
  have hw' : IntegrableOn w (window L) := hw.integrableOn_compact isCompact_Icc
  have hy' : IntegrableOn (fun u => w u * y u) (window L) :=
    (hw.mul hy).integrableOn_compact isCompact_Icc
  have hy2 : IntegrableOn (fun u => w u * y u^2) (window L) :=
    (hw.mul (hy.pow 2)).integrableOn_compact isCompact_Icc
  have h₁ : (fun u => w u * (r * (y u - c))) = fun u => r * (w u * y u - c * w u) := by
    ext; ring
  have h₂ : (fun u => w u * (r * (y u - c) * (r * (y u - c)))) =
      fun u => r^2 * (w u * y u^2 - (2*c) * (w u * y u) + c^2 * w u) := by ext; ring
  have hs : IntegrableOn (fun u => w u * y u^2 - 2*c * (w u * y u)) (window L) :=
    hy2.sub (hy'.const_mul (2*c))
  rw [h₁,h₂, integral_const_mul, integral_const_mul,
    integral_add hs (hw'.const_mul (c^2)),
    integral_sub hy2 (hy'.const_mul (2*c)), integral_sub hy' (hw'.const_mul c)]
  simp_rw [integral_const_mul]
  field_simp
  ring

def spread (D : ℝ → Set (Vec h)) (p L : ℝ) (f : ℝ → ℝ) (N : ℕ) :=
  (N:ℝ) * (mean D p L N (fun u => f (step N*u)^2) -
    mean D p L N (fun u => f (step N*u)) ^ 2)

theorem spread_limit (hL : 0 < L) (hpos : 0 < volume.real (D 0))
    (hw : Controlled L (density (fun y => volume.real (D y)) p) (gauss c))
    (hf : ∀ᶠ y in 𝓝 0, ContinuousAt f y) (hd : HasDerivAt f d 0) :
    Tendsto (spread D p L f) atTop (𝓝 (d^2 * second c L)) := by
  have hfl := controlled_fluct (L := L) hd hf
  have h₁ := mean_limit D hL hpos hw hfl
  have h₂ := mean_limit D hL hpos hw (hfl.mul hfl)
  rw [center_zero hL] at h₁
  rw [second_scale] at h₂
  have ht := h₂.sub (h₁.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at ht
  apply ht.congr'
  filter_upwards [hw.cont, (controlled_of_cont (L := L) hf).cont,
    hw.integrals.eventually (lt_mem_nhds (mass_pos c hL))] with N hN hNC hn
  simp only [spread,mean_eq D _ _ _ _ hpos,fluct]
  have he := centered_variance hN hNC hn (f 0) (Real.sqrt N)
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at he
  exact he

theorem mean_continuous (hL : 0 < L) (hpos : 0 < volume.real (D 0))
    (hw : Controlled L (density (fun y => volume.real (D y)) p) (gauss c))
    (hf : ∀ᶠ y in 𝓝 0, ContinuousAt f y) :
    Tendsto (fun N => mean D p L N (fun u => f (step N*u))) atTop (𝓝 (f 0)) := by
  have ht := mean_limit D hL hpos hw (controlled_of_cont hf)
  have he : expectation c L (fun _ => f 0) = f 0 := by
    rw [expectation, integral_mul_const, mul_comm]
    exact mul_div_cancel_right₀ _ (mass_pos c hL).ne'
  rwa [he] at ht

theorem limit_test (hL : 0 < L) (M : Mat h) (hpos : 0 < volume.real (D 0))
    (hw : Controlled L (density (fun y => volume.real (D y)) p) (gauss c))
    (hv : ∀ᶠ y in 𝓝 0, ContinuousAt (fun y => variance (D y) (quad M)) y)
    (hc : ∀ i j, ∀ᶠ y in 𝓝 0, ContinuousAt (fun y => cov (D y) i j) y)
    (hf : ∀ᶠ y in 𝓝 0, ContinuousAt (fun y => avg (D y) (quad M)) y)
    (hd : HasDerivAt (fun y => avg (D y) (quad M)) d 0)
    (hb : ∀ᶠ N : ℕ in atTop, Amplify.Bound (magnify D N) (window L) (p * step N) N M) :
    variance (D 0) (quad M) + d^2 * second c L ≤
      5.49 * (M * cov (D 0) * (M * cov (D 0))).trace := by
  have h₁ := (mean_continuous hL hpos hw hv).add (spread_limit hL hpos hw hf hd)
  have ha : Tendsto (fun N => Amplify.A (magnify D N) (window L) (p * step N) N)
      atTop (𝓝 (cov (D 0))) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      mean_continuous hL hpos hw (hc i j)
  have hcont : Continuous (fun C : Mat h => 5.49 * (M * C * (M * C)).trace) := by
    unfold Matrix.trace
    fun_prop
  exact le_of_tendsto_of_tendsto h₁ (hcont.continuousAt.tendsto.comp ha) hb

end Zoom

end Stationary
