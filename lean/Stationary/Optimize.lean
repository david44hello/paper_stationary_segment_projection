-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Definitions

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof

theorem optimize {h m d k E : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hE : 0 ≤ E)
    (hlin : ∀ z : ℝ, (2*z*m + d)^2 ≤ E*(h*z^2+k)) :
    (k = 0 → d = 0) ∧ 4*m^2/h + d^2/k ≤ E := by
  have h0 := hlin 0
  have h1 := hlin 1
  rcases hk.eq_or_lt with rfl | hk
  · have hd : d = 0 := by nlinarith only [h0, sq_nonneg d]
    refine ⟨fun _ => hd,?_⟩
    rw [hd,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,div_le_iff₀ hh]
    rw [hd] at h1
    linarith only [h1]
  refine ⟨fun e => False.elim (hk.ne' e),?_⟩
  rcases hE.eq_or_lt with rfl | hE
  · have hd : d = 0 := by nlinarith only [h0, sq_nonneg d]
    have hm : m = 0 := by rw [hd] at h1; nlinarith only [h1, sq_nonneg m]
    simp [hm,hd]
  have hp (z : ℝ) : 0 ≤ (E*h - 4*m^2)*(z*z) + (-4*m*d)*z + (E*k - d^2) := by
    linarith only [hlin z]
  have hr := discrim_le_zero hp
  rw [discrim] at hr
  field_simp
  apply le_of_mul_le_mul_left _ hE
  linarith only [hr]

/-- The scalar inequality furnished by all linear perspectives. -/
def TiltBound {h : ℕ} (K : Set (Vec h)) (C' : Mat h) (p q : ℝ) : Prop :=
  ∀ M : Mat h, M.IsSymm → ∀ a : ℝ,
    let c := (h:ℝ)*a^2 + 2*a*p - q
    let A := M * cov K
    let E := 5.49 * (A*A).trace - variance K (quad M)
    0 ≤ c → 0 ≤ E ∧ (2*a*A.trace + (M*C').trace)^2 ≤ E*c

variable {h : ℕ} {K : Set (Vec h)} {C' : Mat h} {p q : ℝ}

theorem centered (hb : TiltBound K C' p q) (hh : 1 ≤ h)
    (M : Mat h) (hM : M.IsSymm) (z : ℝ) :
    let k := -q-p^2/h
    let A := M * cov K
    let E := 5.49 * (A*A).trace - variance K (quad M)
    let d := (M*C').trace - 2*p*A.trace/h
    0 ≤ (h:ℝ)*z^2+k → 0 ≤ E ∧ (2*z*A.trace + d)^2 ≤ E*((h:ℝ)*z^2+k) := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have ht := hb M hM (z-p/h)
  dsimp only at ht ⊢
  rw [show (h:ℝ)*(z-p/h)^2 + 2*(z-p/h)*p - q =
      (h:ℝ)*z^2 + (-q-p^2/h) by field_simp; ring,
    show 2*(z-p/h)*(M*cov K).trace + (M*C').trace =
      2*z*(M*cov K).trace + ((M*C').trace - 2*p*(M*cov K).trace/h) by ring] at ht
  exact ht

/-- If k were negative, two distinct perspectives would both have zero
curvature. Their slopes cannot both vanish for the inverse covariance test. -/
theorem curvature (hb : TiltBound K C' p q) (hh : 1 ≤ h) (hc : (cov K).PosDef) :
    0 ≤ -q-p^2/h := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  let k := -q-p^2/h
  by_contra! hk
  have hs : 0 < -k/h := div_pos (neg_pos.mpr hk) hp
  let z := Real.sqrt (-k/h)
  have hz : 0 < z := Real.sqrt_pos.mpr hs
  have he : (h:ℝ)*z^2 + k = 0 := by
    rw [show z^2 = -k/h from Real.sq_sqrt hs.le]
    field_simp
    ring
  have hz' (x : ℝ) (hx : (h:ℝ)*x^2+k = 0) :
      2*x*h + ((cov K)⁻¹*C').trace - 2*p*(h:ℝ)/h = 0 := by
    have ht := centered hb hh (cov K)⁻¹ hc.isHermitian.inv.isSymm x
    dsimp only at ht
    have ha := (ht hx.ge).2
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin,
      show (h:ℝ)*x^2 + (-q-p^2/h) = 0 from hx, mul_zero] at ha
    rw [← add_sub_assoc] at ha
    exact sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _))
  have h1 := hz' z he
  have h2 := hz' (-z) (by rwa [neg_sq])
  linarith only [h1,h2,mul_pos hz hp]

theorem optimized (hb : TiltBound K C' p q) (hh : 1 ≤ h) (hc : (cov K).PosDef)
    (M : Mat h) (hM : M.IsSymm) :
    let A := M * cov K
    let k := -q - p^2/h
    let d := (M * C').trace - 2*p*A.trace/h
    0 ≤ k ∧ (k = 0 → d = 0) ∧
      variance K (quad M) + 4*A.trace^2/h + d^2/k ≤ 5.49 * (A*A).trace := by
  have hk := curvature hb hh hc
  have ht (z : ℝ) := centered hb hh M hM z
    (add_nonneg (mul_nonneg (Nat.cast_nonneg h) (sq_nonneg _)) hk)
  have hs := optimize (by exact_mod_cast hh : (0:ℝ) < h) hk (ht 0).1 (fun z => (ht z).2)
  exact ⟨hk,hs.1,by linarith only [hs.2]⟩

end DriftProof

end Stationary
