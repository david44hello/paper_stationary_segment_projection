-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Segments.Vertical
public import Segments.Geometry
public import Segments.StationarityIntegral
public import Stationary.Definitions

@[expose] public section

noncomputable section
namespace Stationary.Ray

set_option autoImplicit false

open Set MeasureTheory Filter Topology Segments
open scoped Polynomial

/-!
# Asymptotic isotropic constant along a ray of segment additions

Section 6, equation (6.1) and immediately after: for any full-dimensional
origin-symmetric convex body `V` in dimension `h + 1`, nonzero direction `e`,
and orthogonal projection matrix `B` with kernel `ℝ • e` (`Projection e B`),
`lim_{t → ∞} iso (addSegment V e t) = iso (B.mulVec '' V)`, and
`t ↦ iso (addSegment V e t)` is a rational function on `t ≥ 0`.
-/

section Helpers

theorem addSegment_zero {n : ℕ} (V : Set (Vec n)) (e : Vec n) :
    addSegment V e 0 = V := by
  ext x
  constructor
  · rintro ⟨v, hv, t, ht, rfl⟩
    have ht0 : t = 0 := le_antisymm ht.2 (by linarith [ht.1])
    simp [ht0, hv]
  · intro hx
    exact ⟨x, hx, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

theorem subset_addSegment {n : ℕ} (V : Set (Vec n)) (e : Vec n) {b : ℝ} (hb : 0 ≤ b) :
    V ⊆ addSegment V e b := by
  intro x hx
  exact ⟨x, hx, 0, ⟨neg_nonpos.mpr hb, hb⟩, by simp⟩

/-- Direct any nonzero vector along the vertical coordinate axis by an orthogonal
linear equivalence, rescaling its length by a strictly positive constant. -/
theorem exists_linearEquiv_vertical {h : ℕ} {e : Vec (h + 1)} (he : e ≠ 0) :
    ∃ (A : Vec (h + 1) ≃ₗ[ℝ] Vec (h + 1)) (c : ℝ),
      0 < c ∧ A e = c • Chord.vertical h := by
  obtain ⟨c, u, hc, hu, heu⟩ := Zono.unit he
  obtain ⟨R, hR, hRu⟩ := orthogonal_vertical hu
  have hr : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr (Matrix.isUnit_det_of_right_inverse hR)
  let A : Vec (h + 1) ≃ₗ[ℝ] Vec (h + 1) := R.toLinearEquiv' hr.invertible
  refine ⟨A, c, hc, ?_⟩
  rw [heu, map_smul, show A u = Chord.vertical h from hRu]

/-- Diagonal scaling factors fixing horizontal coordinates and scaling the vertical coordinate. -/
def scaleVec {h : ℕ} (s : ℝ) : Vec (h + 1) :=
  Fin.cons s (fun _ => 1)

/-- Rescale the vertical coordinate by `t⁻¹`, leaving horizontal coordinates fixed. -/
def scaleVertical {h : ℕ} (t : ℝ) (z : Vec (h + 1)) : Vec (h + 1) :=
  fun i => scaleVec t⁻¹ i * z i

/-- Invertible linear equivalence rescaling the vertical coordinate by `t⁻¹` for `t ≠ 0`. -/
def scaleVerticalEquiv {h : ℕ} {t : ℝ} (ht : t ≠ 0) : Vec (h + 1) ≃ₗ[ℝ] Vec (h + 1) where
  toFun := scaleVertical t
  invFun := scaleVertical t⁻¹
  map_add' z w := by
    ext i
    simp [scaleVertical, mul_add]
  map_smul' a z := by
    ext i
    simp [scaleVertical, mul_left_comm]
  left_inv z := by
    ext i
    cases i using Fin.cases with
    | zero => simp [scaleVertical, scaleVec, mul_inv_cancel_left₀ ht]
    | succ j => simp [scaleVertical, scaleVec]
  right_inv z := by
    ext i
    cases i using Fin.cases with
    | zero => simp [scaleVertical, scaleVec, inv_mul_cancel_left₀ ht]
    | succ j => simp [scaleVertical, scaleVec]

theorem scaleVerticalEquiv_toLinearMap {h : ℕ} {t : ℝ} (ht : t ≠ 0) :
    (scaleVerticalEquiv (h := h) ht).toLinearMap =
      (Matrix.diagonal (scaleVec t⁻¹)).mulVecLin := by
  apply LinearMap.ext
  intro z
  ext i
  simp [scaleVerticalEquiv, scaleVertical, Matrix.mulVec_diagonal]

theorem det_scaleVerticalEquiv {h : ℕ} {t : ℝ} (ht : t ≠ 0) :
    LinearMap.det (scaleVerticalEquiv (h := h) ht).toLinearMap = t⁻¹ := by
  rw [← LinearMap.det_toMatrix', scaleVerticalEquiv_toLinearMap ht,
    Matrix.toMatrix'_mulVecLin, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [scaleVec]

/-- Limiting covariance matrix of the vertically rescaled body: `1/3` in the vertical
entry, `0` on the mixed entries, and `cov Q` on the horizontal block. -/
def prismCov {h : ℕ} (Q : Set (Vec h)) : Mat (h + 1) :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 / 3 : ℝ) (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => cov Q i' j') j) i

theorem det_prismCov {h : ℕ} (Q : Set (Vec h)) :
    (prismCov Q).det = 1 / 3 * (cov Q).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [prismCov, Matrix.submatrix]
  rfl

private theorem tendsto_rat_inv {num : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hnum : Continuous num) (hv₁ : v₁ ≠ 0) :
    Tendsto (fun t : ℝ => num t⁻¹ / (v₀ * t⁻¹ + v₁)) atTop (𝓝 (num 0 / v₁)) := by
  have hcont : ContinuousAt (fun u : ℝ => num u / (v₀ * u + v₁)) 0 :=
    hnum.continuousAt.div (by fun_prop) (by simpa using hv₁)
  have hlim : Tendsto ((fun u : ℝ => num u / (v₀ * u + v₁)) ∘ fun t : ℝ => t⁻¹)
      atTop (𝓝 (num 0 / (v₀ * 0 + v₁))) :=
    hcont.tendsto.comp tendsto_inv_atTop_zero
  simpa only [Function.comp_def, mul_zero, zero_add] using hlim

end Helpers

section ChordMoments

private theorem integrableOn_data {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}
    (hD : Chord.Data Q m r b) {F : Vec h × ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn (fun x => F (x, m x, r x)) Q := by
  obtain ⟨C, hC⟩ := hD.bounded
  let S : Set (Vec h × ℝ × ℝ) := Q ×ˢ (Icc (-C) C ×ˢ Icc (-C) C)
  have hS : IsCompact S := hD.body.compact.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
  have hmeas : Measurable (fun x => F (x, m x, r x)) :=
    hF.measurable.comp (measurable_id.prodMk (hD.measurable_m.prodMk hD.measurable_r))
  refine IntegrableOn.of_bound hD.body.compact.measure_lt_top hmeas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hD.body.compact.measurableSet] with x hx
  exact hM _ ⟨hx, abs_le.mp (hC x hx).1, abs_le.mp (hC x hx).2⟩

private theorem continuous_cons_coord {h : ℕ} (i : Fin (h + 1)) :
    Continuous (fun p : Vec h × ℝ × ℝ => (Fin.cons p.2.1 p.1 : Vec (h + 1)) i) := by
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- Volume of a chord band shifted by `t - b` is linear in `t ≥ 0`. -/
theorem volume_band_add_eq {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b t : ℝ}
    (hD : Chord.Data Q m r b) (ht : 0 ≤ t) :
    volume.real (Chord.band Q m (fun x => r x + (t - b))) =
      (∫ x in Q, 2 * (r x - b)) + 2 * volume.real Q * t := by
  have hQ : MeasurableSet Q := hD.body.compact.measurableSet
  have hS : MeasurableSet (Chord.band Q m (fun x => r x + (t - b))) :=
    Chord.measurableSet_band hQ hD.measurable_m (hD.measurable_r.add measurable_const)
  have hfin : volume (Chord.band Q m (fun x => r x + (t - b))) < ⊤ := by
    have hf := hD.integrableOn_band_add (t - b) (continuous_const (y := (1 : ℝ)))
    simpa [integrableOn_const_iff] using hf
  rw [Chord.volume_band hQ hS hfin (fun x hx => by linarith [hD.width x hx])]
  have heq : (fun x : Vec h => 2 * (r x + (t - b))) =
      (fun x => 2 * (r x - b) + 2 * t) := by
    funext x
    ring
  rw [heq, integral_add (integrableOn_data hD (F := fun p => 2 * (p.2.2 - b)) (by fun_prop))
    (integrableOn_const hD.body.compact.measure_lt_top.ne)]
  simp only [setIntegral_const, smul_eq_mul]
  ring

private def diagIndicator {h : ℕ} (i j : Fin (h + 1)) : ℝ :=
  if i = 0 ∧ j = 0 then 1 else 0

private def centerProd {h : ℕ} (m : Vec h → ℝ) (i j : Fin (h + 1)) (x : Vec h) : ℝ :=
  (Fin.cons (m x) x : Vec (h + 1)) i * (Fin.cons (m x) x : Vec (h + 1)) j

private def momentCoeff0 {h : ℕ} (Q : Set (Vec h)) (m r : Vec h → ℝ) (b : ℝ)
    (i j : Fin (h + 1)) : ℝ :=
  ∫ x in Q, (2 * (r x - b) * centerProd m i j x +
    2 * diagIndicator i j * (r x - b) ^ 3 / 3)

private def momentCoeff1 {h : ℕ} (Q : Set (Vec h)) (m r : Vec h → ℝ) (b : ℝ)
    (i j : Fin (h + 1)) : ℝ :=
  ∫ x in Q, (2 * centerProd m i j x + 2 * diagIndicator i j * (r x - b) ^ 2)

private def momentCoeff2 {h : ℕ} (Q : Set (Vec h)) (r : Vec h → ℝ) (b : ℝ)
    (i j : Fin (h + 1)) : ℝ :=
  ∫ x in Q, 2 * diagIndicator i j * (r x - b)

private def momentCoeff3 {h : ℕ} (Q : Set (Vec h)) (i j : Fin (h + 1)) : ℝ :=
  2 * diagIndicator i j / 3 * volume.real Q

private theorem momentCoeff2_of_ne {h : ℕ} (Q : Set (Vec h)) (r : Vec h → ℝ) (b : ℝ)
    {i j : Fin (h + 1)} (h0 : ¬ (i = 0 ∧ j = 0)) :
    momentCoeff2 Q r b i j = 0 := by
  simp [momentCoeff2, diagIndicator, h0]

private theorem momentCoeff3_of_ne {h : ℕ} (Q : Set (Vec h))
    {i j : Fin (h + 1)} (h0 : ¬ (i = 0 ∧ j = 0)) :
    momentCoeff3 Q i j = 0 := by
  simp [momentCoeff3, diagIndicator, h0]

/-- Raw second moments of a chord band shifted by `t - b` are cubic polynomials in `t ≥ 0`. -/
private theorem integral_band_mul_add_eq {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b t : ℝ}
    (hD : Chord.Data Q m r b) (ht : 0 ≤ t) (i j : Fin (h + 1)) :
    (∫ z in Chord.band Q m (fun x => r x + (t - b)), z i * z j) =
      momentCoeff0 Q m r b i j + momentCoeff1 Q m r b i j * t +
        momentCoeff2 Q r b i j * t ^ 2 + momentCoeff3 Q i j * t ^ 3 := by
  have hQ : MeasurableSet Q := hD.body.compact.measurableSet
  have hS : MeasurableSet (Chord.band Q m (fun x => r x + (t - b))) :=
    Chord.measurableSet_band hQ hD.measurable_m (hD.measurable_r.add measurable_const)
  rw [Chord.integral_band_mul hQ hS (fun x hx => by linarith [hD.width x hx]) i j
    (hD.integrableOn_band_add (t - b) ((continuous_apply i).mul (continuous_apply j)))]
  have hc : Continuous (fun p : Vec h × ℝ × ℝ =>
      (Fin.cons p.2.1 p.1 : Vec (h + 1)) i * (Fin.cons p.2.1 p.1 : Vec (h + 1)) j) :=
    (continuous_cons_coord i).mul (continuous_cons_coord j)
  let g0 : Vec h → ℝ := fun x =>
    2 * (r x - b) * centerProd m i j x + 2 * diagIndicator i j * (r x - b) ^ 3 / 3
  let g1 : Vec h → ℝ := fun x =>
    2 * centerProd m i j x + 2 * diagIndicator i j * (r x - b) ^ 2
  let g2 : Vec h → ℝ := fun x =>
    2 * diagIndicator i j * (r x - b)
  let c3 : ℝ := 2 * diagIndicator i j / 3
  have hg0 : IntegrableOn g0 Q := integrableOn_data hD
    (F := fun p => 2 * (p.2.2 - b) * ((Fin.cons p.2.1 p.1 : Vec (h + 1)) i *
      (Fin.cons p.2.1 p.1 : Vec (h + 1)) j) + 2 * diagIndicator i j * (p.2.2 - b) ^ 3 / 3)
    (by fun_prop)
  have hg1 : IntegrableOn g1 Q := integrableOn_data hD
    (F := fun p => 2 * ((Fin.cons p.2.1 p.1 : Vec (h + 1)) i *
      (Fin.cons p.2.1 p.1 : Vec (h + 1)) j) + 2 * diagIndicator i j * (p.2.2 - b) ^ 2)
    (by fun_prop)
  have hg2 : IntegrableOn g2 Q := integrableOn_data hD
    (F := fun p => 2 * diagIndicator i j * (p.2.2 - b))
    (by fun_prop)
  have hg3 : IntegrableOn (fun _ : Vec h => c3 * t ^ 3) Q :=
    integrableOn_const hD.body.compact.measure_lt_top.ne
  have hg01 : IntegrableOn (fun x => g0 x + g1 x * t) Q := hg0.add (hg1.mul_const t)
  have hg012 : IntegrableOn (fun x => (g0 x + g1 x * t) + g2 x * t ^ 2) Q :=
    hg01.add (hg2.mul_const (t ^ 2))
  have heq : (fun x : Vec h =>
      2 * (r x + (t - b)) * ((Fin.cons (m x) x : Vec (h + 1)) i *
        (Fin.cons (m x) x : Vec (h + 1)) j +
        (if i = 0 ∧ j = 0 then 1 else 0) * (r x + (t - b)) ^ 2 / 3)) =
      (fun x => ((g0 x + g1 x * t) + g2 x * t ^ 2) + c3 * t ^ 3) := by
    funext x
    dsimp only [g0, g1, g2, c3, centerProd, diagIndicator]
    ring
  rw [heq, integral_add hg012 hg3, integral_add hg01 (hg2.mul_const (t ^ 2)),
    integral_add hg0 (hg1.mul_const t),
    integral_mul_const, integral_mul_const, setIntegral_const, smul_eq_mul]
  dsimp only [momentCoeff0, momentCoeff1, momentCoeff2, momentCoeff3, g0, g1, g2, c3]
  ring

end ChordMoments

section VerticalLimit

/-- Vertical-coordinate version of equation (6.1), requiring only nonempty interior
at some positive segment half-length `b`. -/
theorem tendsto_iso_addSegment_vertical_of_regular {h : ℕ} {V : Set (Vec (h + 1))} {b : ℝ}
    (hk : IsCompact V) (hv : Convex ℝ V) (hs : ∀ z, z ∈ V ↔ -z ∈ V)
    (hb : 0 < b) (hf : (interior (addSegment V (Chord.vertical h) b)).Nonempty) :
    Tendsto (fun t : ℝ => iso (addSegment V (Chord.vertical h) t))
      atTop (𝓝 (iso (Chord.base V))) := by
  obtain ⟨m, r, hD, hband, _⟩ := Chord.exists_data V b hk hv hs hb hf
  let Q := Chord.base V
  have hQpos : 0 < volume.real Q := hD.body.vol_pos
  have h2Qne : 2 * volume.real Q ≠ 0 := by positivity
  let v₀ : ℝ := ∫ x in Q, 2 * (r x - b)
  let K : ℝ → Set (Vec (h + 1)) := fun t => addSegment V (Chord.vertical h) t
  let K' : ℝ → Set (Vec (h + 1)) := fun t => scaleVertical t '' K t
  have hvol' : ∀ t : ℝ, 0 < t → volume.real (K' t) = v₀ * t⁻¹ + 2 * volume.real Q := by
    intro t ht
    have hKt : IsCompact (K t) := Zono.compact_segment hk (Chord.vertical h) t
    change volume.real (scaleVerticalEquiv ht.ne' '' K t) = _
    rw [Zono.volume_linear (scaleVerticalEquiv ht.ne') hKt, det_scaleVerticalEquiv ht.ne',
      abs_of_pos (inv_pos.mpr ht), show K t = _ from hband t ht.le, volume_band_add_eq hD ht.le]
    dsimp only [v₀, Q]
    field_simp
  have hvol_tendsto : Tendsto (fun t : ℝ => volume.real (K' t)) atTop (𝓝 (2 * volume.real Q)) := by
    have hlin : Tendsto (fun t : ℝ => v₀ * t⁻¹ + 2 * volume.real Q) atTop
        (𝓝 (2 * volume.real Q)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul v₀).add tendsto_const_nhds
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hvol' t ht).symm
  have hcov_entry : ∀ i j : Fin (h + 1),
      Tendsto (fun t : ℝ => cov (K' t) i j) atTop (𝓝 (prismCov Q i j)) := by
    intro i j
    have hcov_eq : ∀ t : ℝ, 0 < t → cov (K' t) i j =
        (t⁻¹ * (scaleVec t⁻¹ i * scaleVec t⁻¹ j) *
          (momentCoeff0 Q m r b i j + momentCoeff1 Q m r b i j * t +
            momentCoeff2 Q r b i j * t ^ 2 + momentCoeff3 Q i j * t ^ 3)) /
          (v₀ * t⁻¹ + 2 * volume.real Q) := by
      intro t ht
      have hKt : IsCompact (K t) := Zono.compact_segment hk (Chord.vertical h) t
      change cov (scaleVerticalEquiv ht.ne' '' K t) i j = _
      rw [cov, Matrix.of_apply, Zono.avg_linear (scaleVerticalEquiv ht.ne') hKt]
      change (∫ z in K t, (scaleVec t⁻¹ i * z i) * (scaleVec t⁻¹ j * z j)) / volume.real (K t) = _
      have hpull : (∫ z in K t, (scaleVec t⁻¹ i * z i) * (scaleVec t⁻¹ j * z j)) =
          (scaleVec t⁻¹ i * scaleVec t⁻¹ j) * ∫ z in K t, z i * z j := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hKt.measurableSet fun z _ => ?_
        ring
      rw [hpull, ← mul_div_mul_left _ (volume.real (K t)) (inv_ne_zero ht.ne')]
      have hden : t⁻¹ * volume.real (K t) = v₀ * t⁻¹ + 2 * volume.real Q := by
        rw [show K t = _ from hband t ht.le, volume_band_add_eq hD ht.le]
        dsimp only [v₀, Q]
        field_simp
      rw [hden, show K t = _ from hband t ht.le, integral_band_mul_add_eq hD ht.le i j]
      dsimp only [Q]
      ring
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        have hlim := tendsto_rat_inv
          (num := fun u : ℝ => momentCoeff0 Q m r b 0 0 * u ^ 3 +
            momentCoeff1 Q m r b 0 0 * u ^ 2 + momentCoeff2 Q r b 0 0 * u +
            2 / 3 * volume.real Q)
          (v₀ := v₀) (v₁ := 2 * volume.real Q) (by fun_prop) h2Qne
        have hval : (momentCoeff0 Q m r b 0 0 * 0 ^ 3 +
            momentCoeff1 Q m r b 0 0 * 0 ^ 2 + momentCoeff2 Q r b 0 0 * 0 +
            2 / 3 * volume.real Q) / (2 * volume.real Q) = prismCov Q 0 0 := by
          simp only [prismCov, Matrix.of_apply, Fin.cases_zero]
          field_simp [hQpos.ne']
          ring
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hcov_eq t ht]
        congr 1
        simp only [scaleVec, Fin.cons_zero, momentCoeff3, diagIndicator, and_self, ↓reduceIte]
        field_simp [ht.ne']
      | succ j' =>
        have hlim := tendsto_rat_inv
          (num := fun u : ℝ => momentCoeff0 Q m r b 0 j'.succ * u ^ 2 +
            momentCoeff1 Q m r b 0 j'.succ * u)
          (v₀ := v₀) (v₁ := 2 * volume.real Q) (by fun_prop) h2Qne
        have hval : (momentCoeff0 Q m r b 0 j'.succ * 0 ^ 2 +
            momentCoeff1 Q m r b 0 j'.succ * 0) / (2 * volume.real Q) = prismCov Q 0 j'.succ := by
          simp [prismCov]
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hcov_eq t ht]
        congr 1
        have hno : ¬ ((0 : Fin (h + 1)) = 0 ∧ j'.succ = 0) :=
          fun h => Fin.succ_ne_zero j' h.2
        rw [momentCoeff2_of_ne _ _ _ hno, momentCoeff3_of_ne _ hno]
        simp only [scaleVec, Fin.cons_zero, Fin.cons_succ]
        field_simp [ht.ne']
        ring
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hlim := tendsto_rat_inv
          (num := fun u : ℝ => momentCoeff0 Q m r b i'.succ 0 * u ^ 2 +
            momentCoeff1 Q m r b i'.succ 0 * u)
          (v₀ := v₀) (v₁ := 2 * volume.real Q) (by fun_prop) h2Qne
        have hval : (momentCoeff0 Q m r b i'.succ 0 * 0 ^ 2 +
            momentCoeff1 Q m r b i'.succ 0 * 0) / (2 * volume.real Q) = prismCov Q i'.succ 0 := by
          simp [prismCov]
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hcov_eq t ht]
        congr 1
        have hno : ¬ (i'.succ = 0 ∧ (0 : Fin (h + 1)) = 0) :=
          fun h => Fin.succ_ne_zero i' h.1
        rw [momentCoeff2_of_ne _ _ _ hno, momentCoeff3_of_ne _ hno]
        simp only [scaleVec, Fin.cons_zero, Fin.cons_succ]
        field_simp [ht.ne']
        ring
      | succ j' =>
        have hlim := tendsto_rat_inv
          (num := fun u : ℝ => momentCoeff0 Q m r b i'.succ j'.succ * u +
            2 * ∫ x in Q, x i' * x j')
          (v₀ := v₀) (v₁ := 2 * volume.real Q) (by fun_prop) h2Qne
        have hval : (momentCoeff0 Q m r b i'.succ j'.succ * 0 +
            2 * ∫ x in Q, x i' * x j') / (2 * volume.real Q) = prismCov Q i'.succ j'.succ := by
          simp only [prismCov, Matrix.of_apply, Fin.cases_succ, cov, avg, mul_zero, zero_add]
          exact mul_div_mul_left _ _ two_ne_zero
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hcov_eq t ht]
        congr 1
        have hno : ¬ (i'.succ = 0 ∧ j'.succ = 0) :=
          fun h => Fin.succ_ne_zero i' h.1
        have hm1 : momentCoeff1 Q m r b i'.succ j'.succ = 2 * ∫ x in Q, x i' * x j' := by
          simp [momentCoeff1, centerProd, diagIndicator, integral_const_mul]
        rw [hm1, momentCoeff2_of_ne _ _ _ hno, momentCoeff3_of_ne _ hno]
        simp only [scaleVec, Fin.cons_succ]
        field_simp [ht.ne']
        ring
  have hcov_tendsto : Tendsto (fun t : ℝ => cov (K' t)) atTop (𝓝 (prismCov Q)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hcov_entry i j
  have hdet_tendsto : Tendsto (fun t : ℝ => (cov (K' t)).det) atTop (𝓝 ((prismCov Q).det)) :=
    (continuous_id.matrix_det.tendsto (prismCov Q)).comp hcov_tendsto
  have hiso' : Tendsto (fun t : ℝ => iso (K' t)) atTop (𝓝 (iso Q)) := by
    have hraw : Tendsto (fun t : ℝ => 12 ^ (h + 1) * (cov (K' t)).det / volume.real (K' t) ^ 2)
        atTop (𝓝 (12 ^ (h + 1) * (prismCov Q).det / (2 * volume.real Q) ^ 2)) :=
      (hdet_tendsto.const_mul (12 ^ (h + 1))).div (hvol_tendsto.pow 2) (pow_ne_zero 2 h2Qne)
    have hlim_eq : 12 ^ (h + 1) * (prismCov Q).det / (2 * volume.real Q) ^ 2 = iso Q := by
      rw [det_prismCov, iso, pow_succ]
      ring
    rwa [hlim_eq] at hraw
  refine hiso'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact Zono.iso_linear (scaleVerticalEquiv ht.ne') (Zono.compact_segment hk (Chord.vertical h) t)

/-- Vertical-coordinate version of equation (6.1) for a full-dimensional body `V`. -/
theorem tendsto_iso_addSegment_vertical {h : ℕ} {V : Set (Vec (h + 1))} (hV : Body V) :
    Tendsto (fun t : ℝ => iso (addSegment V (Chord.vertical h) t))
      atTop (𝓝 (iso (Chord.base V))) :=
  tendsto_iso_addSegment_vertical_of_regular hV.compact hV.convex hV.symm zero_lt_one
    (hV.full.mono (interior_mono (subset_addSegment V (Chord.vertical h) zero_le_one)))

end VerticalLimit

section GeneralCoordinates

/-- Equation (6.1) in arbitrary linear coordinates, requiring only nonempty interior
of `addSegment V e b` at some positive length `b`. -/
theorem tendsto_iso_addSegment_atTop_of_regular {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} {B : Matrix (Fin h) (Fin (h + 1)) ℝ} {b : ℝ}
    (hk : IsCompact V) (hv : Convex ℝ V) (hs : ∀ x, x ∈ V ↔ -x ∈ V)
    (hb : 0 < b) (hf : (interior (addSegment V e b)).Nonempty)
    (he : e ≠ 0) (hB : Projection e B) :
    Tendsto (fun t : ℝ => iso (addSegment V e t)) atTop (𝓝 (iso (B.mulVec '' V))) := by
  obtain ⟨A, c, hc, ha⟩ := exists_linearEquiv_vertical he
  have hkA : IsCompact (A '' V) := hk.image A.toContinuousLinearEquiv.continuous
  have hvA : Convex ℝ (A '' V) := hv.linear_image A.toLinearMap
  have hsA : ∀ y, y ∈ A '' V ↔ -y ∈ A '' V := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (hs x).mp hx, map_neg A x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, (hs x).mp hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  have hfA : (interior (addSegment (A '' V) (Chord.vertical h) (b * c))).Nonempty := by
    rw [← Chord.segmentImage hc ha V b]
    exact ((Chord.segmentBody hk hv hs hf).linear_image A).full
  have hvert := tendsto_iso_addSegment_vertical_of_regular hkA hvA hsA (mul_pos hb hc) hfA
  have hbase : iso (Chord.base (A '' V)) = iso (B.mulVec '' V) := by
    simpa [addSegment_zero] using
      Chord.iso_base_linear_image hB hc ha hk (le_refl (0 : ℝ))
  rw [hbase] at hvert
  have hcomp : Tendsto (fun t : ℝ => iso (addSegment (A '' V) (Chord.vertical h) (t * c)))
      atTop (𝓝 (iso (B.mulVec '' V))) :=
    hvert.comp (tendsto_id.atTop_mul_const hc)
  refine hcomp.congr fun t => ?_
  rw [← Chord.segmentImage hc ha V t, Zono.iso_linear A (Zono.compact_segment hk e t)]

/-- Equation (6.1): `lim_{t → ∞} iso (addSegment V e t) = iso (B.mulVec '' V)` for any
full-dimensional origin-symmetric convex body `V` in dimension `h + 1`, nonzero `e`,
and `Projection e B`. -/
theorem tendsto_iso_addSegment_atTop {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} {B : Matrix (Fin h) (Fin (h + 1)) ℝ}
    (hV : Body V) (he : e ≠ 0) (hB : Projection e B) :
    Tendsto (fun t : ℝ => iso (addSegment V e t)) atTop (𝓝 (iso (B.mulVec '' V))) :=
  tendsto_iso_addSegment_atTop_of_regular hV.compact hV.convex hV.symm zero_lt_one
    (hV.full.mono (interior_mono (subset_addSegment V e zero_le_one))) he hB

/-- Equation (6.1) for a `Stationary.Family` assuming regularity at some positive length. -/
theorem tendsto_value_atTop_of_regular {h : ℕ} (F : Family h) (hr : ∃ b, F.regular b) :
    Tendsto F.value atTop (𝓝 (iso F.B)) := by
  obtain ⟨b, hb, hf⟩ := hr
  exact tendsto_iso_addSegment_atTop_of_regular F.compact F.convex F.symm hb hf F.ne F.projection

/-- Equation (6.1) for a `Stationary.Family` whose base summand `F.V` is a `Body`. -/
theorem tendsto_value_atTop {h : ℕ} (F : Family h) (hV : Body F.V) :
    Tendsto F.value atTop (𝓝 (iso F.B)) :=
  tendsto_iso_addSegment_atTop hV F.ne F.projection

end GeneralCoordinates

section Rationality

/-- Raw second-moment relation `iso S = 12^(h+1) * det (∫ z in S, z i * z j) / vol(S)^(h+3)`,
valid even when `volume.real S = 0`. -/
private theorem iso_eq_det_div_pow {h : ℕ} (S : Set (Vec (h + 1))) :
    iso S = 12 ^ (h + 1) * (Matrix.of fun i j => ∫ z in S, z i * z j).det /
      volume.real S ^ (h + 3) := by
  by_cases hv : volume.real S = 0
  · simp [iso, hv]
  · have hmat : (Matrix.of fun i j => ∫ z in S, z i * z j) = volume.real S • cov S := by
      ext i j
      simp [cov, avg]
      field_simp [hv]
    rw [iso, hmat, Matrix.det_smul, Fintype.card_fin, pow_add (volume.real S) (h + 1) 2]
    field_simp [hv]

/-- By the chord integration, `iso (addSegment V e t)` is a rational function of `t ≥ 0`,
with denominator strictly positive on `(0, ∞)` (and on `[0, ∞)` whenever `0 < volume.real V`). -/
theorem exists_polynomials_iso_addSegment_of_regular {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} {b : ℝ}
    (hk : IsCompact V) (hv : Convex ℝ V) (hs : ∀ x, x ∈ V ↔ -x ∈ V)
    (hb : 0 < b) (hf : (interior (addSegment V e b)).Nonempty) (he : e ≠ 0) :
    ∃ P Q : ℝ[X],
      (∀ t : ℝ, 0 < t → 0 < Q.eval t) ∧
      (0 < volume.real V → ∀ t : ℝ, 0 ≤ t → 0 < Q.eval t) ∧
      ∀ t : ℝ, 0 ≤ t → iso (addSegment V e t) = P.eval t / Q.eval t := by
  obtain ⟨A, c, hc, ha⟩ := exists_linearEquiv_vertical he
  have hkA : IsCompact (A '' V) := hk.image A.toContinuousLinearEquiv.continuous
  have hvA : Convex ℝ (A '' V) := hv.linear_image A.toLinearMap
  have hsA : ∀ y, y ∈ A '' V ↔ -y ∈ A '' V := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (hs x).mp hx, map_neg A x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, (hs x).mp hx, ?_⟩
      rw [map_neg, hxy, neg_neg]
  have hfA : (interior (addSegment (A '' V) (Chord.vertical h) (b * c))).Nonempty := by
    rw [← Chord.segmentImage hc ha V b]
    exact ((Chord.segmentBody hk hv hs hf).linear_image A).full
  obtain ⟨m, r, hD, hband, _⟩ := Chord.exists_data (A '' V) (b * c) hkA hvA hsA (mul_pos hb hc) hfA
  let B₀ := Chord.base (A '' V)
  let v₀ : ℝ := ∫ x in B₀, 2 * (r x - b * c)
  let v₁ : ℝ := 2 * volume.real B₀
  have hv₀_eq : v₀ = volume.real (A '' V) := by
    have h0 := volume_band_add_eq hD (le_refl (0 : ℝ))
    rw [← hband 0 le_rfl, addSegment_zero] at h0
    dsimp only [v₀, B₀]
    linarith
  have hv₀_nonneg : 0 ≤ v₀ := hv₀_eq ▸ ENNReal.toReal_nonneg
  have hv₁_pos : 0 < v₁ := mul_pos two_pos hD.body.vol_pos
  let Vpoly : ℝ[X] := Polynomial.C v₀ + Polynomial.C v₁ * Polynomial.X
  let M : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ[X] := Matrix.of fun i j =>
    Polynomial.C (momentCoeff0 B₀ m r (b * c) i j) +
      Polynomial.C (momentCoeff1 B₀ m r (b * c) i j) * Polynomial.X +
      Polynomial.C (momentCoeff2 B₀ r (b * c) i j) * Polynomial.X ^ 2 +
      Polynomial.C (momentCoeff3 B₀ i j) * Polynomial.X ^ 3
  let S : ℝ[X] := Polynomial.C c * Polynomial.X
  let P : ℝ[X] := (Polynomial.C (12 ^ (h + 1) : ℝ) * M.det).comp S
  let Q : ℝ[X] := (Vpoly ^ (h + 3)).comp S
  have hQ_eval : ∀ t : ℝ, Q.eval t = (v₀ + v₁ * (c * t)) ^ (h + 3) := by
    intro t
    simp [Q, Vpoly, S]
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · intro t ht
    rw [hQ_eval]
    exact pow_pos (add_pos_of_nonneg_of_pos hv₀_nonneg (mul_pos hv₁_pos (mul_pos hc ht))) _
  · intro hvol t ht
    rw [hQ_eval]
    have hv₀_pos : 0 < v₀ := by
      rw [hv₀_eq, Zono.volume_linear A hk]
      exact mul_pos (abs_pos.mpr A.isUnit_det'.ne_zero) hvol
    exact pow_pos (add_pos_of_pos_of_nonneg hv₀_pos
      (mul_nonneg hv₁_pos.le (mul_nonneg hc.le ht))) _
  · intro t ht
    have hs_nonneg : 0 ≤ t * c := mul_nonneg ht hc.le
    rw [← Zono.iso_linear A (Zono.compact_segment hk e t), Chord.segmentImage hc ha V t,
      iso_eq_det_div_pow]
    have hvol_s : volume.real (addSegment (A '' V) (Chord.vertical h) (t * c)) =
        v₀ + v₁ * (c * t) := by
      rw [hband (t * c) hs_nonneg, volume_band_add_eq hD hs_nonneg]
      dsimp only [v₀, v₁, B₀]
      ring
    have hdet_s : (Matrix.of fun i j =>
        ∫ z in addSegment (A '' V) (Chord.vertical h) (t * c), z i * z j).det =
        (M.det).eval (c * t) := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
        hband (t * c) hs_nonneg, integral_band_mul_add_eq hD hs_nonneg i j]
      simp only [M, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [B₀]
      ring
    have hP_eval : P.eval t = 12 ^ (h + 1) * (M.det).eval (c * t) := by
      simp [P, S]
    rw [hvol_s, hdet_s, hP_eval, hQ_eval]

/-- Section 6 immediately after (6.1): for any `Body V` and `e ≠ 0`, `iso (addSegment V e t)`
is rational in `t ≥ 0`, with strictly positive denominator on `[0, ∞)`. -/
theorem exists_polynomials_iso_addSegment {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} (hV : Body V) (he : e ≠ 0) :
    ∃ P Q : ℝ[X],
      (∀ t : ℝ, 0 ≤ t → 0 < Q.eval t) ∧
      ∀ t : ℝ, 0 ≤ t → iso (addSegment V e t) = P.eval t / Q.eval t := by
  obtain ⟨P, Q, _, hQ0, heq⟩ := exists_polynomials_iso_addSegment_of_regular
    hV.compact hV.convex hV.symm zero_lt_one
    (hV.full.mono (interior_mono (subset_addSegment V e zero_le_one))) he
  exact ⟨P, Q, hQ0 hV.vol_pos, heq⟩

/-- Rationality of `F.value` on `t ≥ 0` for a `Stationary.Family` regular at some positive length. -/
theorem exists_polynomials_value_of_regular {h : ℕ} (F : Family h) (hr : ∃ b, F.regular b) :
    ∃ P Q : ℝ[X],
      (∀ t : ℝ, 0 < t → 0 < Q.eval t) ∧
      ∀ t : ℝ, 0 ≤ t → F.value t = P.eval t / Q.eval t := by
  obtain ⟨b, hb, hf⟩ := hr
  obtain ⟨P, Q, hQpos, _, heq⟩ := exists_polynomials_iso_addSegment_of_regular
    F.compact F.convex F.symm hb hf F.ne
  exact ⟨P, Q, hQpos, heq⟩

/-- Rationality of `F.value` on `t ≥ 0` for a `Stationary.Family` with `Body F.V`. -/
theorem exists_polynomials_value {h : ℕ} (F : Family h) (hV : Body F.V) :
    ∃ P Q : ℝ[X],
      (∀ t : ℝ, 0 ≤ t → 0 < Q.eval t) ∧
      ∀ t : ℝ, 0 ≤ t → F.value t = P.eval t / Q.eval t :=
  exists_polynomials_iso_addSegment hV F.ne

/-- Continuity of `t ↦ iso (addSegment V e t)` on `[0, ∞)` for any `Body V` and `e ≠ 0`. -/
theorem continuousOn_iso_addSegment {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} (hV : Body V) (he : e ≠ 0) :
    ContinuousOn (fun t : ℝ => iso (addSegment V e t)) (Ici 0) := by
  obtain ⟨P, Q, hQ, heq⟩ := exists_polynomials_iso_addSegment hV he
  exact (P.continuous.continuousOn.div Q.continuous.continuousOn
    fun t ht => (hQ t ht).ne').congr fun t ht => heq t ht

/-- Differentiability of `s ↦ iso (addSegment V e s)` at every `t > 0`, assuming regularity
at some positive segment half-length `b`. -/
theorem differentiableAt_iso_addSegment_of_regular {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} {b t : ℝ}
    (hk : IsCompact V) (hv : Convex ℝ V) (hs : ∀ x, x ∈ V ↔ -x ∈ V)
    (hb : 0 < b) (hf : (interior (addSegment V e b)).Nonempty)
    (he : e ≠ 0) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s : ℝ => iso (addSegment V e s)) t := by
  obtain ⟨P, Q, hQ, _, heq⟩ :=
    exists_polynomials_iso_addSegment_of_regular hk hv hs hb hf he
  have hd : DifferentiableAt ℝ (fun s : ℝ => P.eval s / Q.eval s) t :=
    P.differentiableAt.div Q.differentiableAt (hQ t ht).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs'
  exact heq s hs'.le

/-- Differentiability of `s ↦ iso (addSegment V e s)` at every `t > 0` for `Body V` and `e ≠ 0`. -/
theorem differentiableAt_iso_addSegment {h : ℕ} {V : Set (Vec (h + 1))}
    {e : Vec (h + 1)} {t : ℝ} (hV : Body V) (he : e ≠ 0) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s : ℝ => iso (addSegment V e s)) t :=
  differentiableAt_iso_addSegment_of_regular hV.compact hV.convex hV.symm zero_lt_one
    (hV.full.mono (interior_mono (subset_addSegment V e zero_le_one))) he ht

end Rationality

end Stationary.Ray
