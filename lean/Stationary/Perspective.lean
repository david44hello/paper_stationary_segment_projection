-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.DriftCore

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof

variable {h : ℕ} {B : ℝ → Set (Vec h)} {J : Set ℝ} {t : ℝ}

def factor (a y : ℝ) := 1 + a*y
def change (t a y : ℝ) := t + y/factor a y
def domain (J : Set ℝ) (t a : ℝ) := {y | 0 < factor a y ∧ change t a y ∈ J}
def perspective (B : ℝ → Set (Vec h)) (t a y : ℝ) :=
  (fun x => factor a y • x) '' B (change t a y)

@[simp] theorem factor_zero (a : ℝ) : factor a 0 = 1 := by simp [factor]
@[simp] theorem change_zero (t a : ℝ) : change t a 0 = t := by simp [change]
@[simp] theorem perspective_zero (B : ℝ → Set (Vec h)) (t a : ℝ) :
    perspective B t a 0 = B t := by simp [perspective]

theorem domain_zero (ht : t ∈ J) (a : ℝ) : 0 ∈ domain J t a := by
  simp [domain,ht]

theorem perspective_weights (a t : ℝ) {x y r s : ℝ} (hx : 0 < factor a x)
    (hy : 0 < factor a y) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    let w := factor a (r*x+s*y)
    let u := r * factor a x / w
    let v := s * factor a y / w
    0 < w ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧
      u * change t a x + v * change t a y = change t a (r*x+s*y) := by
  have he : r * factor a x + s * factor a y = factor a (r*x+s*y) := by
    unfold factor; linarith only [hrs]
  have hw : 0 < factor a (r*x+s*y) := by
    rw [← he]
    rcases hr.eq_or_lt with hr | hr
    · rw [← hr,zero_add] at hrs
      rw [hrs,one_mul,← hr,zero_mul,zero_add]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos hr hx) (mul_nonneg hs hy.le)
  refine ⟨hw, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div,he,div_self hw.ne']
  · unfold change
    field_simp
    linarith only [congrArg (fun z => z*t) he]

theorem Sections.perspective_sections (s : Sections B J) (t a : ℝ) :
    Sections (perspective B t a) (domain J t a) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hf : ContinuousAt (factor a) y := by unfold factor; fun_prop
    have hc : ContinuousAt (change t a) y :=
      continuousAt_const.add (continuousAt_id.div hf hy.1.ne')
    exact inter_mem (hf.eventually (lt_mem_nhds hy.1)) (hc.preimage_mem_nhds (s.isOpen.mem_nhds hy.2))
  · intro x hx y hy r v hr hv hrv
    obtain ⟨h1,h2,h3,h4,h5⟩ := perspective_weights a t hx.1 hy.1 hr hv hrv
    exact ⟨h1, h5 ▸ s.convex hx.2 hy.2 h2 h3 h4⟩
  · intro y hy
    exact (s.body _ hy.2).linear_image (LinearEquiv.smulOfNeZero ℝ (Vec h) _ hy.1.ne')
  · rintro x hx y hy _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩ r v hr hv hrv
    obtain ⟨h1,h2,h3,h4,h5⟩ := perspective_weights a t hx.1 hy.1 hr hv hrv
    have hi := s.interp _ hx.2 _ hy.2 X hX Y hY _ _ h2 h3 h4
    rw [h5] at hi
    refine ⟨_,hi,?_⟩
    simp only [smul_add,smul_smul,mul_div_cancel₀ _ h1.ne']

theorem perspective_volume (s : Sections B J) {a y : ℝ} (hy : y ∈ domain J t a) :
    volume.real (perspective B t a y) =
      factor a y ^ h * volume.real (B (change t a y)) := by
  let A := LinearEquiv.smulOfNeZero ℝ (Vec h) _ hy.1.ne'
  have he : A.toLinearMap = factor a y • (LinearMap.id : Vec h →ₗ[ℝ] Vec h) := rfl
  change volume.real (A '' _) = _
  rw [Zono.volume_linear A (s.body _ hy.2).compact, he, LinearMap.det_smul, LinearMap.det_id,
    mul_one, abs_of_pos (pow_pos hy.1 _), Module.finrank_pi, Fintype.card_fin]

theorem perspective_quadratic (_s : Sections B J) {a y : ℝ} (hy : y ∈ domain J t a) (M : Mat h) :
    avg (perspective B t a y) (quad M) =
      factor a y ^ 2 * avg (B (change t a y)) (quad M) := by
  let A := LinearEquiv.smulOfNeZero ℝ (Vec h) _ hy.1.ne'
  have he (x : Vec h) : quad M (A x) = factor a y ^ 2 * quad M x := by
    change quad M (factor a y • x) = _
    rw [quad, quad, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, sq, mul_assoc]
  change avg (A '' _) _ = _
  rw [avg_image,funext he,Chord.Forward.avg_mul]

theorem perspective_deriv (s : Sections B J) (ht : t ∈ J) {C' : Mat h}
    (hd : ∀ i j, HasDerivAt (fun y => cov (B y) i j) (C' i j) t) (a : ℝ) (M : Mat h) :
    HasDerivAt (fun y => avg (perspective B t a y) (quad M))
      (2*a*(M*cov (B t)).trace + (M*C').trace) 0 := by
  have hf : HasDerivAt (factor a) a 0 := by
    have hm := ((hasDerivAt_id' (0:ℝ)).const_mul a).const_add 1
    rw [mul_one] at hm
    exact hm
  have hc : HasDerivAt (change t a) 1 0 := by
    have hm := ((hasDerivAt_id' (0:ℝ)).div hf (by simp)).const_add t
    simp only [factor_zero, zero_mul, one_mul, sub_zero, one_pow, div_one] at hm
    exact hm
  have hh := (hf.fun_pow 2).mul ((s.quad_deriv ht hd M).comp_of_eq 0 hc (change_zero t a).symm)
  simp only [factor_zero,change_zero, Weight.avg_quad (s.body _ ht), Function.comp_apply,
    Nat.cast_ofNat,one_pow, mul_one,one_mul] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [(s.perspective_sections t a).isOpen.mem_nhds (domain_zero ht a)] with y hy
  exact perspective_quadratic s hy M

end DriftProof

end Stationary
