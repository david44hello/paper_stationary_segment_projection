-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Corner
public import Stationary.Lower
public import Stationary.Loss

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

open Chord Chord.Forward Chord.Stats

/-- All data needed in the scalar proof, extracted below from a genuine
stationary family in dimension h+1. -/
structure Sample where
  h : ℕ
  x : Lower.Chord
  C : Mat h
  pos : C.PosDef
  moments : Lower.Moments x
  trH : x.H = (C - 1).trace
  trJ : x.J = (1 - C⁻¹).trace
  estimate : ((1 - C⁻¹) * (1 - C⁻¹)).trace ≤ 5.49 * x.z
  comparison : 1 ≤ 1 / (x.u * C.det)
  transfer : x.J = x.D * x.corner
  weighted : Corner h x.corner

variable {h : ℕ} {Q : Set (Vec h)} {r m : Vec h → ℝ} {b δ : ℝ}

/-- Construct every moment and trace entry for a family in normalized coordinates. -/
theorem sample_band (hh : 2 ≤ h) (var : Inputs.QuadraticVariance)
    (hd : Data Q m r b) (hb : 0 < b) (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hnp : ¬ Prism (band Q m r) (vertical h))
    (hrev : iso Q ≤ iso (band Q m r))
    (hstat : HasDerivAt (fun t : ℝ => iso (band Q m (fun x => r x + (t-b)))) 0 b)
    (hδ : volume.real (band Q m (fun x => r x + (0-b))) ≤ δ * volume.real (band Q m r)) :
    ∃ S : Sample, S.h = h ∧ S.x.D = δ := by
  have hz := z_pos hd hb hK hnp
  have hl := range_lower hd hb hK hδ
  have hp := fraction_pos hh hd hb hl hz
  have hr := avg_r_pos hb hd
  obtain ⟨d, hc, hj⟩ := realize_corner hd hb hK hi hp hl
  obtain ⟨hz',hw⟩ := residual_estimates hh hd hb hl hp
  let x : Lower.Chord := ⟨δ, s Q m r, z Q r, w Q r, u Q r, avg Q (fun y => m y ^ 2),
    (cov Q - 1).trace, (1 - (cov Q)⁻¹).trace, d⟩
  have hu : 0 < u Q r := by unfold u; positivity
  have hm : Lower.Moments x := by
    refine ⟨?_, hz, hz', ?_, ?_, hu, ?_, ?_, mean_mass hd hl⟩
    · exact average_nonneg hd.body fun y hy => mul_nonneg
        (div_nonneg (hb.le.trans (hd.width y hy)) hr.le) (sq_nonneg _)
    · exact le_trans (by dsimp [x]; linarith [div_nonneg (sq_nonneg (z Q r)) hp.le] :
        -(x.D) * x.z ≤ z Q r ^ 2 / δ - δ * z Q r) (third_lower hd hb hl hp)
    · change w Q r ≤ 5 * δ ^ 3
      apply (div_le_iff₀ (pow_pos hp 3)).mp
      linarith [div_nonneg hz.le (sq_nonneg δ)]
    · dsimp [x]
      linarith only [basic hd hb hK hi]
    · dsimp [x]
      rw [ell_eq hd (stationarity_identity hd hb hK hi hstat), t_eq hd hb]
      ring
  have hcomp : u Q r * (cov Q).det ≤ 1 :=
    le_of_not_gt fun hf => hrev.not_gt (strict_of_product hd hb hK hi hf)
  have hpos := hd.body.cov_posDef
  exact ⟨⟨h, x, cov Q, hpos, hm, rfl, rfl, reverse_small hh var hd hb hK hi,
    (one_le_div (mul_pos hu hpos.det_pos)).mpr hcomp, hj, hc⟩, rfl, rfl⟩

theorem sample_of_feasible (hh : 2 ≤ h) (var : Inputs.QuadraticVariance)
    (F : Family h) (hF : F.feasible b) : ∃ S : Sample, S.h = h ∧ S.x.D = F.fraction b := by
  obtain ⟨G,c,_,hw,hP,hstat,hi,hδ,hQ,hval,hnp⟩ := F.normalize hF.1
  have hb := hstat.1.1
  have hiK := hstat.1.2
  unfold Family.K at hiK
  rw [hw] at hiK
  obtain ⟨m,r,hd,he,_⟩ := exists_data G.V (b*c) G.compact G.convex G.symm hb hiK
  have he' (t : ℝ) (ht : 0 ≤ t) :
      G.K t = band (base G.V) m (fun x => r x + (t-b*c)) := by
    rw [Family.K, hw]
    exact he t ht
  have hk : G.K (b*c) = band (base G.V) m r := by simpa using he' _ hb.le
  have hbase : G.B = base G.V := by
    unfold Family.B base
    rw [hP, show (tailMatrix h).mulVec = fun x => x ∘ Fin.succ from funext tailMatrix_mul]
  have hK := G.body hstat.1
  have hn := mt hnp hF.2.1
  rw [hk] at hK hi hn
  rw [hw] at hn
  have hrev := hF.2.2
  rw [← hval, ← hQ, Family.value, hk, hbase] at hrev
  refine sample_band hh var hd hb hK hi hn hrev ?_ ?_
  · apply hstat.2.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hb] with t ht
    exact congrArg iso (he' t ht.le).symm
  · have he0 : G.K 0 = G.V := by
      ext x
      simp [Family.K, addSegment]
    rw [← he' 0 le_rfl, he0, ← hδ, Family.fraction, hk,
      div_mul_cancel₀ _ hK.vol_pos.ne']

theorem sample_lower (hw : Weighted) :
    ((2 * Lower.s0 / Real.sqrt 0.596 : ℝ) : EReal) ≤
      liminf (fun i : Sample => (↑(Real.sqrt ((i.h:ℝ)+1) * i.x.D) : EReal))
        (comap Sample.h atTop) := by
  let l := comap Sample.h atTop
  have hh : Tendsto Sample.h l atTop := tendsto_comap
  have hn : Tendsto (fun i : Sample => (i.h:ℝ) + 1) l atTop :=
    tendsto_atTop_add_const_right l (1:ℝ) (tendsto_natCast_atTop_atTop.comp hh)
  apply Lower.le_liminf_scaled (x := Sample.x) hn (Eventually.of_forall Sample.moments)
  · have hl := Loss.eventual_trace_bounds (z := fun i : Sample => i.x.z)
      (H := fun i => i.x.H) (J := fun i => i.x.J) (u := fun i => i.x.u)
      (Lower.tendsto_D_smallVolume l Sample.x) (Eventually.of_forall fun i => i.moments.z_le)
      (Eventually.of_forall fun i => ⟨i.h,i.C,i.pos,i.trH,i.trJ,i.estimate,i.comparison⟩)
    exact ⟨hl.1, hl.2⟩
  · exact Eventually.of_forall Sample.transfer
  · apply Lower.WeightedBound.of_base_dimension (h := Sample.h)
    intro ε hε
    filter_upwards [hh.eventually (hw ε hε)] with i hi
    obtain ⟨S, hs, hv, f, hc, hp, he, hm, hcorner⟩ := i.weighted
    rw [hcorner]
    exact hi S hs hv f hc hp he hm

theorem lower_threshold (var : Inputs.QuadraticVariance) (hw : Weighted)
    (hb : IsCoboundedUnder (· ≥ ·) atTop (scaled false)) :
    2 * Lower.s0 / Real.sqrt 0.596 ≤ liminf (scaled false) atTop := by
  apply Lower.le_liminf_scaled_sInf (h := Sample.h) (D := fun i => i.x.D)
    (S := fun h => {q : ℝ | ∃ (F : Family h) (b : ℝ), F.feasible b ∧ q = F.fraction b})
    _ (sample_lower hw) hb
  filter_upwards [eventually_ge_atTop 2] with k hk
  rintro _ ⟨F,b,hF,rfl⟩
  exact sample_of_feasible hk var F hF

end Stationary
