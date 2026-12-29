-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.ProductsBodyMoments
public import Stationary.Products

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {n : ℕ} {V : Set (Vec n)} {w : Vec n} {b : ℝ}

def line (r : ℝ) : Set (Vec 1) := {x | x 0 ∈ Icc (-r) r}

theorem line_body {r : ℝ} (hr : 0 < r) : Body (line r) := by
  have hi : line r = Icc (fun _ => -r) (fun _ => r) := by
    ext x
    simp [line, mem_Icc, Pi.le_def, Fin.forall_fin_one]
  refine ⟨by rw [hi]; exact isCompact_Icc, by rw [hi]; exact convex_Icc _ _, ?_, ?_⟩
  · intro x
    simp only [line, mem_ofPred, mem_Icc, Pi.neg_apply]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (continuous_apply (0 : Fin 1)).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (by simpa using hr) (by simpa using hr))

theorem line_add {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    addSegment (line r) (1 : Vec 1) t = line (r+t) := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,s,⟨hs,hs'⟩,rfl⟩
    simp only [line, mem_ofPred, mem_Icc, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    constructor <;> linarith
  rintro ⟨hx,hx'⟩
  have he (s : ℝ) (hs : s ∈ Icc (-t) t) (hu : x 0 - s ∈ Icc (-r) r) :
      x ∈ addSegment (line r) (1 : Vec 1) t := by
    refine ⟨x - s • (1 : Vec 1), ?_, s, hs, by simp⟩
    simpa [line] using hu
  rcases lt_or_ge (x 0) (-r) with h|h
  · exact he (x 0 + r) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  rcases lt_or_ge r (x 0) with h'|h'
  · exact he (x 0 - r) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  exact he 0 ⟨by linarith,ht⟩ ⟨by linarith,by linarith⟩

theorem line_integral (r : ℝ) (f : ℝ → ℝ) :
    (∫ x in line r, f (x 0)) = ∫ x in Icc (-r) r, f x :=
  (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f (Icc (-r) r)

theorem line_pencil {r : ℝ} (hr : 0 < r) :
    Pencil (line r) 1 (2*r) (1/r) (Matrix.of fun _ _ => r^2) (Matrix.of fun _ _ => 3*r) := by
  refine ⟨line_body hr, ?_, ?_⟩
  · intro t ht
    rw [line_add hr.le ht]
    have hv := line_integral (r+t) (fun _ => 1)
    simp only [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith : -(r+t) ≤ r+t)] at hv
    rw [hv]
    field_simp
    ring
  · intro t ht i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, line_add hr.le ht,
      line_integral (r+t) (fun x => 3*x*x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(r+t) ≤ r+t)]
    simp only [mul_assoc, ← sq, intervalIntegral.integral_const_mul, integral_pow,
      momentTerm, Matrix.of_apply, Pi.one_apply]
    norm_num
    field_simp
    ring

/-- Rectangle with half-widths 1 and r plus the diagonal generator (ε,ε). -/
def hexagon (r ε : ℝ) := strip (line r) 1 ε

def area (r ε : ℝ) := r + (r+1)*ε

def shiftSq (r ε : ℝ) := ε^2 * (3*r+(r+1)*ε)

/-- Three times the second moment integral divided by four. -/
def hexMoment (r ε : ℝ) : Mat 2 :=
  !![r + (3*r+1)*ε + shiftSq r ε, shiftSq r ε;
    shiftSq r ε, r^3 + (r^3 + 3*r^2)*ε + shiftSq r ε]

theorem hexagon_vol {r ε : ℝ} (hr : 0 < r) (he : 0 ≤ ε) :
    volume.real (hexagon r ε) = 4 * area r ε := by
  rw [hexagon, strip, (line_pencil hr).cylinder.vol ε he, area]
  field_simp
  ring

theorem hexagon_moment {r ε : ℝ} (hr : 0 < r) (he : 0 ≤ ε) (i j : Fin 2) :
    (∫ x in hexagon r ε, 3 * x i * x j) = 4 * hexMoment r ε i j := by
  rw [hexagon, strip, (line_pencil hr).cylinder.mom ε he]
  have hel (a : ℝ) (H : Mat 1) : enlarge a H = !![a,0;0,H 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hel, hel]
  fin_cases i <;> fin_cases j <;>
    norm_num [up,pt,hexMoment,shiftSq,momentTerm] <;> field_simp <;> ring

theorem iso_of_moment {v : ℝ} (hv : volume.real V = v) (M : Mat n)
    (hm : ∀ i j : Fin n, (∫ x in V, 3 * x i * x j) = M i j) :
    iso V = 4 ^ n * M.det / v ^ (n+2) := by
  have h : (3 : ℝ) • cov V = v⁻¹ • M := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, cov, Matrix.of_apply, avg, hv, ← hm]
    simp only [mul_assoc, integral_const_mul, div_eq_mul_inv]
    ring
  have hd := congrArg Matrix.det h
  simp only [Matrix.det_smul, Fintype.card_fin, inv_pow] at hd
  rw [iso, hv, show (12 : ℝ) = 4 * 3 by norm_num, mul_pow, mul_assoc, hd, pow_add]
  ring

theorem hexagon_det (r ε : ℝ) :
    (hexMoment r ε).det = (area r ε)^4 - 2*r^2*ε^2 * (area r ε) := by
  simp only [hexMoment, Matrix.det_fin_two_of, shiftSq, area]
  ring

theorem hexagon_iso {r ε : ℝ} (hr : 0 < r) (he : 0 ≤ ε) :
    iso (hexagon r ε) = 1 - 2*r^2*ε^2 / (area r ε)^3 := by
  have hm : ∀ i j : Fin 2, (∫ x in hexagon r ε, 3 * x i * x j) =
      ((4 : ℝ) • hexMoment r ε) i j := hexagon_moment hr he
  rw [iso_of_moment (hexagon_vol hr he) _ hm, Matrix.det_smul, Fintype.card_fin, hexagon_det]
  have ha : 0 < area r ε := by unfold area; positivity
  field_simp
  ring


theorem add_comm_segment (V : Set (Vec n)) (w u : Vec n) (a b : ℝ) :
    addSegment (addSegment V w a) u b = addSegment (addSegment V u b) w a := by
  ext x
  constructor
  · rintro ⟨_,⟨v,hv,t,ht,rfl⟩,s,hs,rfl⟩
    exact ⟨_,⟨v,hv,s,hs,rfl⟩,t,ht,add_right_comm _ _ _⟩
  · rintro ⟨_,⟨v,hv,t,ht,rfl⟩,s,hs,rfl⟩
    exact ⟨_,⟨v,hv,s,hs,rfl⟩,t,ht,add_right_comm _ _ _⟩

theorem cylinder_segment (V : Set (Vec n)) (w : Vec n) (b : ℝ) :
    addSegment (Zono.cylinder V) (pt w 0) b = Zono.cylinder (addSegment V w b) := by
  ext x
  change _ ↔ x 0 ∈ Icc (-1 : ℝ) 1 ∧ proj n x ∈ addSegment V w b
  constructor
  · rintro ⟨p,⟨hp,hp'⟩,t,ht,rfl⟩
    exact ⟨by simpa using hp, proj n p,hp',t,ht,by simp⟩
  · rintro ⟨hx,y,hy,t,ht,h⟩
    refine ⟨pt y (x 0),⟨hx,?_⟩,t,ht,?_⟩
    · change proj n (pt y (x 0)) ∈ V
      rwa [proj_pt]
    · apply Geometry.ext <;> simp [h]

theorem add_scaled (V : Set (Vec n)) (w : Vec n) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    addSegment V (c • w) b = addSegment V w (b*c) := by
  ext x
  constructor
  · rintro ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩
    refine ⟨y,hy,t*c,⟨?_,?_⟩,by rw [smul_smul]⟩ <;> nlinarith
  · rintro ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩
    refine ⟨y,hy,t/c,⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr ht'⟩,?_⟩
    · rwa [neg_mul]
    · rw [smul_smul, div_mul_cancel₀ _ hc.ne']

def speed (ε : ℝ) := (1+2*ε)/(1+ε)

def planeDir (ε : ℝ) : Vec 2 := speed ε • pt (1 : Vec 1) 0

theorem speed_pos {ε : ℝ} (he : 0 ≤ ε) : 0 < speed ε := by unfold speed; positivity

theorem speed_eq {ε : ℝ} (he : 0 ≤ ε) : speed ε * (1+ε) = 1+2*ε :=
  div_mul_cancel₀ _ (by positivity)

theorem plane_length {ε : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ b) :
    addSegment (hexagon 1 ε) (planeDir ε) b = hexagon (1+b*speed ε) ε := by
  unfold hexagon strip planeDir
  rw [add_scaled _ _ (speed_pos he), add_comm_segment, cylinder_segment,
    line_add zero_le_one (mul_nonneg hb (speed_pos he).le)]

theorem plane_value {ε : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ b) :
    iso (addSegment (hexagon 1 ε) (planeDir ε) b) = planarValue ε (b*speed ε) := by
  have := speed_pos he
  rw [plane_length he hb, hexagon_iso (by positivity) he]
  unfold planarValue area
  rw [show 1 + b * speed ε + (1 + b * speed ε + 1) * ε =
    (1 + b * speed ε) * (1 + ε) + ε by ring]

theorem hexagon_body {ε : ℝ} (he : 0 ≤ ε) : Body (hexagon 1 ε) := by
  have h := cylinder_body (line_body zero_lt_one)
  apply segmentBody h.compact h.convex h.symm
  exact h.full.mono (interior_mono fun x hx => ⟨x,hx,0,⟨neg_nonpos.mpr he, he⟩,by simp⟩)

def hexSlope (ε : ℝ) : Mat 2 :=
  let u := ε^2*(3+ε)
  !![1+3*ε+u,u;u,3+9*ε+u]

def planeH (ε : ℝ) : Mat 2 := (1+2*ε)⁻¹ • hexMoment 1 ε
def planeT (ε : ℝ) : Mat 2 := (speed ε / (1+2*ε)) • hexSlope ε

theorem plane_pencil {ε : ℝ} (he : 0 ≤ ε) :
    Pencil (hexagon 1 ε) (planeDir ε) (4*(1+2*ε)) 1 (planeH ε) (planeT ε) := by
  have hp := speed_pos he
  have h0 : (1 + 2*ε) ≠ 0 := by positivity
  refine ⟨hexagon_body he,?_,?_⟩
  · intro b hb
    rw [plane_length he hb, hexagon_vol (by positivity) he, area]
    linear_combination 4*b*(speed_eq he)
  intro b hb i j
  rw [plane_length he hb, hexagon_moment (by positivity) he, momentTerm, planeH, planeT,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have ha (x y u : ℝ) : 4 * (1 + 2*ε) *
      ((1 + 2*ε)⁻¹ * x + b * (speed ε / (1 + 2*ε) * y) + u) =
      4 * (x + b*speed ε*y + (1+2*ε)*u) := by field_simp
  rw [ha]
  fin_cases i <;> fin_cases j <;>
    norm_num [hexMoment,hexSlope,shiftSq,planeDir,pt] <;> try ring1
  linear_combination b^3*(speed ε)^2*(speed_eq he)

end Stationary.Products
