-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.FacetGeometry
public import Stationary.Normalize
public import Segments.ForwardWeighted
public import Segments.PrismCovariance

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Perturb
open Facet Chord.Geometry
variable {h : ℕ} {R : Rows h}

@[fun_prop] theorem cont_Z : Continuous (Z (h := h)) := by
  unfold Z normSq dotProduct
  fun_prop

@[fun_prop] theorem cont_W (R : Rows h) : Continuous (W R) := by
  unfold W C
  fun_prop

@[fun_prop] theorem cont_m (R : Rows h) : Continuous (m R) := by
  unfold m
  fun_prop

/-- The summand before adding the variable vertical segment. -/
def V (R : Rows h) := Chord.band (B R) (m R) (W R)

def P (R : Rows h) := avg (B R) (W R)

def b (R : Rows h) (t : ℝ) := Real.sqrt ((h : ℝ) + 1) / t - P R

def density (R : Rows h) (t : ℝ) (x : Vec h) :=
  1 + t * (W R x - P R) / Real.sqrt ((h : ℝ) + 1)


open Filter Topology

theorem hi_attained (R : Rows h) (x : Vec h) : ∃ i, hi R x = lift R x i := by
  obtain ⟨i, _, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (lift R x)
  exact ⟨i, hi'⟩

theorem lo_attained (R : Rows h) (x : Vec h) : ∃ i, lo R x = lift R x i := by
  obtain ⟨i, _, hi'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (lift R x)
  exact ⟨i, hi'⟩

/-- The original cube in product coordinates, including its degenerate fibers. -/
theorem cube_chord (R : Rows h) (x : Vec h) (z : ℝ) :
    lift R x + (fun _ => z / ((h : ℝ)+1)) ∈ cube (h+1) ↔
      z ∈ Icc (m R x - C R x) (m R x + C R x) := by
  have hn : 0 < (h : ℝ)+1 := by positivity
  rw [Zono.mem_cube, mem_Icc]
  simp only [Pi.add_apply, mem_Icc, m, C, p]
  constructor
  · intro hz
    obtain ⟨i, he⟩ := hi_attained R x
    obtain ⟨j, hl⟩ := lo_attained R x
    rw [he, hl]
    have hi' := (div_le_iff₀ hn).mp (show z / ((h : ℝ)+1) ≤ 1 - lift R x i by
      linarith [(hz i).2])
    have lo' := (le_div_iff₀ hn).mp (show -1 - lift R x j ≤ z / ((h : ℝ)+1) by
      linarith [(hz j).1])
    constructor <;> linarith
  · rintro ⟨hl, hu⟩ i
    have hi' : z / ((h : ℝ)+1) ≤ 1 - hi R x := (div_le_iff₀ hn).mpr (by linarith)
    have lo' : -1 - lo R x ≤ z / ((h : ℝ)+1) := (le_div_iff₀ hn).mpr (by linarith)
    constructor <;> linarith [lift_le_hi R x i, lo_le_lift R x i]

theorem cube_base (hR : Facet.Frame R) : B0 R = R.mulVec '' cube (h+1) := by
  have hn : 0 < (h : ℝ)+1 := by positivity
  ext x
  change p R x ≤ 1 ↔ _
  constructor
  · intro hx
    have hc : 0 ≤ C R x := mul_nonneg hn.le (sub_nonneg.mpr hx)
    refine ⟨_, (cube_chord R x (m R x)).mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [Matrix.mulVec_add, project_lift hR, project_const hR, add_zero]
  · rintro ⟨y, hy, rfl⟩
    have he : lift R (R.mulVec y) + (fun _ => (∑ j, y j) / ((h : ℝ)+1)) = y := by
      ext i
      simp [lift_project hR]
    obtain ⟨hl, hu⟩ := (cube_chord R (R.mulVec y) _).mp (he.symm ▸ hy :
      lift R (R.mulVec y) + (fun _ => (∑ j, y j) / ((h : ℝ)+1)) ∈ cube (h+1))
    have hc : 0 ≤ C R (R.mulVec y) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc hn)

theorem extrema_neg (R : Rows h) (x : Vec h) :
    hi R (-x) = -lo R x ∧ lo R (-x) = -hi R x := by
  have he (i : Fin (h+1)) : lift R (-x) i = -lift R x i := by
    simp [lift, Matrix.mulVec_neg]
  obtain ⟨i, hi'⟩ := hi_attained R x
  obtain ⟨j, hl'⟩ := lo_attained R x
  obtain ⟨k, hk⟩ := hi_attained R (-x)
  obtain ⟨l, hl⟩ := lo_attained R (-x)
  constructor
  · linarith [he k, he j, lo_le_lift R x k, lift_le_hi R (-x) j]
  · linarith [he l, he i, lift_le_hi R x l, lo_le_lift R (-x) i]

theorem p_even (R : Rows h) (x : Vec h) : p R (-x) = p R x := by
  simp only [p, (extrema_neg R x).1, (extrema_neg R x).2]
  ring

theorem m_odd (R : Rows h) (x : Vec h) : m R (-x) = -m R x := by
  simp only [m, (extrema_neg R x).1, (extrema_neg R x).2]
  ring

theorem W_even (R : Rows h) (x : Vec h) : W R (-x) = W R x := by
  simp [W, C, p_even, Z, normSq]

theorem p_zero (R : Rows h) : p R 0 = 0 := by
  obtain ⟨i, hi'⟩ := hi_attained R 0
  obtain ⟨j, hl'⟩ := lo_attained R 0
  simp [p, hi', hl', lift]

theorem W_zero_pos (R : Rows h) : 0 < W R 0 := by
  have hz : Z (0 : Vec h) < 0 := by
    simp only [Z, normSq, zero_dotProduct, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  unfold W C
  rw [p_zero]
  linarith [(Nat.cast_nonneg (α := ℝ) h)]

theorem body_B0 (hR : Facet.Frame R) : Body (B0 R) := by
  refine ⟨?_, ?_, fun x => by simp [B0, p_even], 0, ?_⟩
  · rw [cube_base hR]
    exact (cube_body _).compact.image R.mulVecLin.continuous_of_finiteDimensional
  · rw [cube_base hR]
    exact (cube_body _).convex.linear_image R.mulVecLin
  · exact mem_interior_iff_mem_nhds.mpr <| mem_of_superset
      ((isOpen_lt (cont_p R) (continuous_const (y := (1 : ℝ)))).mem_nhds
        (show p R 0 < 1 by rw [p_zero]; exact zero_lt_one)) fun _ hx => le_of_lt hx


theorem normSq_convex (x y : Vec h) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (had : a + d = 1) :
    normSq (a • x + d • y) ≤ a * normSq x + d * normSq y := by
  simp only [normSq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : d = 1 - a := by linarith
  have hp := mul_nonneg (mul_nonneg ha hd) (sq_nonneg (x i - y i))
  rw [he] at hp ⊢
  linarith

theorem convex_Z : ConvexOn ℝ univ (Z (h := h)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a d ha hd had
  simp only [Z, smul_eq_mul, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith [normSq_convex x y ha hd had, congrArg (fun r => r * ((h : ℝ)+1)) had]

theorem plus_eq (R : Rows h) (x : Vec h) :
    W R x + m R x = ((h : ℝ)+1) * (1 - hi R x) - 2 * Z x := by
  unfold W C m p
  ring

theorem minus_eq (R : Rows h) (x : Vec h) :
    W R x - m R x = ((h : ℝ)+1) * (1 + lo R x) - 2 * Z x := by
  unfold W C m p
  ring

theorem endpoints (R : Rows h) (x y : Vec h) {a d : ℝ} (ha : 0 ≤ a)
    (hd : 0 ≤ d) (had : a+d = 1) :
    a * (W R x + m R x) + d * (W R y + m R y) ≤
      W R (a • x + d • y) + m R (a • x + d • y) ∧
    a * (W R x - m R x) + d * (W R y - m R y) ≤
      W R (a • x + d • y) - m R (a • x + d • y) := by
  have hz := convex_Z.2 (mem_univ x) (mem_univ y) ha hd had
  simp only [smul_eq_mul] at hz
  have hlin (i : Fin (h+1)) : lift R (a • x + d • y) i =
      a * lift R x i + d * lift R y i := by
    simp [lift, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hn : 0 ≤ (h : ℝ)+1 := by positivity
  have hs : (a+d) * ((h : ℝ)+1) = (h : ℝ)+1 := by rw [had, one_mul]
  constructor
  · simp only [plus_eq]
    obtain ⟨i, hi'⟩ := hi_attained R (a • x + d • y)
    rw [hi', hlin]
    linarith [mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (lift_le_hi R x i) ha)
      (mul_le_mul_of_nonneg_left (lift_le_hi R y i) hd)) hn]
  · simp only [minus_eq]
    obtain ⟨i, lo'⟩ := lo_attained R (a • x + d • y)
    rw [lo', hlin]
    linarith [mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (lo_le_lift R x i) ha)
      (mul_le_mul_of_nonneg_left (lo_le_lift R y i) hd)) hn]

theorem zero_interior_B (R : Rows h) : (0 : Vec h) ∈ interior (B R) := by
  have hp : p R 0 < 1 := by rw [p_zero]; exact zero_lt_one
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(cont_p R).continuousAt.eventually (gt_mem_nhds hp),
    (cont_W R).continuousAt.eventually (lt_mem_nhds (W_zero_pos R))] with x hx hy
  exact ⟨le_of_lt hx, le_of_lt hy⟩

theorem body_B (hR : Facet.Frame R) : Body (B R) := by
  refine ⟨(body_B0 hR).compact.inter_right (isClosed_le continuous_const (cont_W R)),
    ?_, fun x => by simp [B, B0, p_even, W_even], 0, zero_interior_B R⟩
  intro x hx y hy a d ha hd had
  refine ⟨(body_B0 hR).convex hx.1 hy.1 ha hd had, ?_⟩
  obtain ⟨hp, hm⟩ := endpoints R x y ha hd had
  linarith [mul_nonneg ha hx.2, mul_nonneg hd hy.2]

theorem data (hR : Facet.Frame R) : Chord.Data (B R) (m R) (W R) 0 := by
  have hB := body_B hR
  refine ⟨hB, fun _ hx => hx.2, ⟨hB.convex, fun x _ y _ _ _ ha hd had =>
    (endpoints R x y ha hd had).1⟩, ⟨hB.convex, fun x _ y _ _ _ ha hd had =>
    (endpoints R x y ha hd had).2⟩, fun x _ => W_even R x, fun x _ => m_odd R x,
    (cont_m R).measurable, (cont_W R).measurable, ?_⟩
  obtain ⟨c, hc⟩ := hB.compact.exists_bound_of_continuousOn (cont_m R).continuousOn
  obtain ⟨d, hd⟩ := hB.compact.exists_bound_of_continuousOn (cont_W R).continuousOn
  exact ⟨max c d, fun x hx => by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(hc x hx).trans (le_max_left _ _), (hd x hx).trans (le_max_right _ _)⟩⟩


theorem compact_V (hR : Facet.Frame R) : IsCompact (V R) := by
  obtain ⟨c, hc⟩ := (data hR).bounded
  let E := (Zono.coords h).toContinuousLinearEquiv
  have hcyl : IsCompact (E ⁻¹' (Icc (-(2*c)) (2*c) ×ˢ B R)) :=
    E.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod (body_B hR).compact)
  have hp := (proj h).continuous_of_finiteDimensional
  have hm := (cont_m R).comp hp
  have hw := (cont_W R).comp hp
  apply hcyl.of_isClosed_subset
  · exact ((body_B hR).compact.isClosed.preimage hp).inter
      ((isClosed_le (hm.sub hw) (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) (hm.add hw)))
  · intro z hz
    obtain ⟨hx, hl, hr⟩ := mem_band.mp hz
    obtain ⟨h₁, h₂⟩ := hc _ hx
    change z 0 ∈ Icc (-(2*c)) (2*c) ∧ proj h z ∈ B R
    refine ⟨⟨?_, ?_⟩, hx⟩ <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).2]

theorem convex_V (hR : Facet.Frame R) : Convex ℝ (V R) := by
  intro x hx y hy a d ha hd had
  obtain ⟨hx, hl, hu⟩ := mem_band.mp hx
  obtain ⟨hy, gl, gu⟩ := mem_band.mp hy
  obtain ⟨hp, hm⟩ := endpoints R (proj h x) (proj h y) ha hd had
  apply mem_band.mpr
  rw [map_add, map_smul, map_smul]
  refine ⟨(body_B hR).convex hx hy ha hd had, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_Icc]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left gl hd]
  · linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left gu hd]

theorem symm_V (R : Rows h) (z : Vec (h+1)) : z ∈ V R ↔ -z ∈ V R := by
  simp only [V, mem_band, map_neg, Pi.neg_apply, m_odd, W_even, B, B0,
    mem_ofPred_eq, p_even, mem_Icc]
  constructor <;> rintro ⟨hx, hl, hu⟩ <;> exact ⟨hx, by linarith, by linarith⟩

theorem zero_interior_V (R : Rows h) : (0 : Vec (h+1)) ∈ interior (V R) := by
  have hm : m R 0 = 0 := by
    have he := m_odd R 0
    rw [neg_zero] at he
    linarith
  have hp := (proj h).continuous_of_finiteDimensional
  have hl := (isOpen_lt (((cont_m R).sub (cont_W R)).comp hp) (continuous_apply 0))
  have hu := (isOpen_lt (continuous_apply 0) (((cont_m R).add (cont_W R)).comp hp))
  have h₀ : B R ∈ 𝓝 (proj h 0) := by
    rw [map_zero]
    exact mem_interior_iff_mem_nhds.mp (zero_interior_B R)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hp.continuousAt h₀,
    hl.mem_nhds (x := 0) (by simp [hm, W_zero_pos R]),
    hu.mem_nhds (x := 0) (by simp [hm, W_zero_pos R])] with x hx hxl hxu
  exact mem_band.mpr ⟨hx, le_of_lt hxl, le_of_lt hxu⟩

theorem body_V (hR : Facet.Frame R) : Body (V R) :=
  ⟨compact_V hR, convex_V hR, symm_V R, 0, zero_interior_V R⟩

def F (hR : Facet.Frame R) : Family h :=
  along (V R) (compact_V hR) (convex_V hR) (symm_V R)

theorem base_V (R : Rows h) : Chord.base (V R) = B R := by
  rw [base_eq]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_band.mp hz).1
  · intro hx
    refine ⟨pt x (m R x), mem_band.mpr ?_, proj_pt _ _⟩
    rw [proj_pt, pt_zero]
    exact ⟨hx, by linarith [hx.2], by linarith [hx.2]⟩

@[simp] theorem F_B (hR : Facet.Frame R) : (F hR).B = B R :=
  (base_along _ _ _ _).trans (base_V R)

@[simp] theorem F_V (hR : Facet.Frame R) : (F hR).V = V R := rfl

theorem body_K (hR : Facet.Frame R) {s : ℝ} (hs : 0 ≤ s) : Body ((F hR).K s) := by
  apply Chord.segmentBody (compact_V hR) (convex_V hR) (symm_V R)
  exact (body_V hR).full.mono (interior_mono (fun z hz =>
    ⟨z, hz, 0, ⟨neg_nonpos.mpr hs, hs⟩, by simp⟩))

theorem regular (hR : Facet.Frame R) {s : ℝ} (hs : 0 < s) : (F hR).regular s :=
  ⟨hs, (body_K hR hs.le).full⟩

theorem K_eq (hR : Facet.Frame R) {s : ℝ} (hs : 0 ≤ s) :
    (F hR).K s = Chord.band (B R) (m R) (fun x => W R x + s) := by
  have hQ : Body (Chord.base (V R)) := by rw [base_V]; exact body_B hR
  have hu : ∀ x ∈ Chord.base (V R), pt x (m R x + W R x) ∈ V R := by
    rw [base_V]
    intro x hx
    apply mem_band.mpr
    rw [proj_pt, pt_zero]
    exact ⟨hx, by linarith [hx.2], le_rfl⟩
  have hmove := moving (b := 0) (convex_V hR) (symm_V R) hQ hu
    (fun _ hz => (mem_band.mp hz).2.2) (m R) (W R)
    (by intros; ring) (by intros; rw [m_odd, W_even]; ring) s hs
  rw [base_V, sub_zero] at hmove
  exact hmove

end Stationary.Perturb
