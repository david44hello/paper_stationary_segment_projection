-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Normalize
public import Stationary.Loss

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

open Chord
variable {h : ℕ}

theorem add_segment_twice (V : Set (Vec (h+1))) (w : Vec (h+1))
    {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    addSegment (addSegment V w b) w t = addSegment V w (b+t) := by
  ext x
  constructor
  · rintro ⟨_, ⟨v,hv,r,⟨hr,hr'⟩,rfl⟩,s,⟨hs,hs'⟩,rfl⟩
    exact ⟨v,hv,r+s,⟨by linarith, by linarith⟩,by rw [add_smul, add_assoc]⟩
  · rintro ⟨v,hv,r,⟨hr,hr'⟩,rfl⟩
    by_cases h₁ : r < -b
    · refine ⟨v + (-b) • w, ⟨v,hv,-b,⟨le_rfl,by linarith⟩,rfl⟩,r+b,
        ⟨by linarith, by linarith⟩,?_⟩
      rw [add_assoc, ← add_smul, show -b + (r+b) = r by ring]
    by_cases h₂ : b < r
    · refine ⟨v + b • w, ⟨v,hv,b,⟨by linarith, le_rfl⟩,rfl⟩,r-b,
        ⟨by linarith, by linarith⟩,?_⟩
      rw [add_assoc, ← add_smul, show b + (r-b) = r by ring]
    exact ⟨v + r • w, ⟨v,hv,r,⟨not_lt.mp h₁,not_lt.mp h₂⟩,rfl⟩,0,
      ⟨by linarith, ht⟩,by simp⟩

theorem iso_pos {n : ℕ} {S : Set (Vec n)} (hS : Body S) : 0 < iso S := by
  have := hS.cov_posDef.det_pos
  have := hS.vol_pos
  unfold iso
  positivity

theorem stationary_right (F : Family h) {b : ℝ} (hs : F.stationary b) :
    HasDerivWithinAt (fun t => Real.log (iso (addSegment (F.K b) F.w t))) 0 (Ici 0) 0 := by
  have hpos : 0 < F.value b := iso_pos (F.body hs.1)
  have h := (hs.2.log hpos.ne').comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add b)
    (by simp)
  simp only [zero_div, zero_mul] at h
  apply h.hasDerivWithinAt.congr
  · intro t ht
    simp [Family.value, Family.K, add_segment_twice _ _ hs.1.1.le
      (show 0 ≤ t from ht)]
  · simp [Family.value, Family.K, add_segment_twice _ _ hs.1.1.le
      (le_refl (0:ℝ))]

theorem linear_of_endpoints (bounds : EndpointBounds) (proj : Inputs.ProjectionVolume) :
    LinearBound := by
  obtain ⟨A, hA, proj⟩ := proj
  refine ⟨12 * A^2 * Real.exp 1.46, by positivity, ?_⟩
  intro h hh F b hs
  obtain ⟨G,c,_,hw,hP,hstat,hcov,_,hQ,hval,_⟩ := F.normalize hs
  have hK := G.body hstat.1
  have hbase : Body G.B := by
    have hr := hstat.1.2
    unfold Family.K at hr
    rw [hw] at hr
    have he : G.B = base G.V := by
      unfold Family.B base
      rw [hP, show (tailMatrix h).mulVec = fun x => x ∘ Fin.succ from funext tailMatrix_mul]
    rw [he]
    exact Geometry.body_base G.compact G.convex G.symm hstat.1.1.le hr
  have he : normSq G.w = 1 := hw.symm ▸ vertical_unit h
  have hp := proj hh _ hK hcov G.w G.P he G.projection
  obtain ⟨D, hd, _, hu⟩ := bounds hh _ hK hcov G.w G.P he G.projection
  rw [G.project_K hstat.1.1.le] at hd hu hp
  have hv := hK.vol_pos
  have hq := hbase.vol_pos
  let p := volume.real (G.K (b*c)) / (2 * volume.real G.B)
  have hpos : 0 < p := by unfold p; positivity
  have hd0 : D/p = 0 := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hd (stationary_right G hstat)
  have hD : D = 0 := (div_eq_zero_iff.mp hd0).resolve_right hpos.ne'
  have hp' : 1 / (2*p) ≤ A * Real.sqrt (↑(h+1 : ℕ)) := by
    rw [Nat.cast_add, Nat.cast_one, show 1 / (2*p) =
      volume.real G.B / volume.real (G.K (b*c)) by unfold p; field_simp]
    exact hp
  rw [hD, sub_zero] at hu
  rw [Family.ratio, ← hQ, ← hval b]
  apply hu.trans
  have h := mul_le_mul_of_nonneg_right (Loss.prefactor_le hpos hp') (Real.exp_pos 1.46).le
  rw [mul_right_comm (12 * A^2), Nat.cast_add, Nat.cast_one] at h
  exact h

theorem theorem_1_2_of_parts (bounds : EndpointBounds) (proj : Inputs.ProjectionVolume)
    (prod : ProductExamples) (five : FiveExample) (one : OneExtra) : LossLaw :=
  ⟨linear_of_endpoints bounds proj, prod, five, noReversal_of_oneExtra one⟩

end Stationary
