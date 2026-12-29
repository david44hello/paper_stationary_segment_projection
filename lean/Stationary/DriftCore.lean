-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.SectionContinuity
public import Stationary.Truncation
public import Stationary.Amplify
public import Stationary.WeightedMoments

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof

open Zoom

def Marginals : Prop := ∀ {h : ℕ} (D : ℝ → Set (Vec h)) (I : Set ℝ),
  Convex ℝ I → IsCompact I → IsCompact (Amplify.graph D I) →
  (∀ y ∈ I, Body (D y)) → Interpolates D I → ∀ (s : ℝ) (N : ℕ),
  Amplify.MarginalLogConcave D I s N

variable {h : ℕ} {B : ℝ → Set (Vec h)} {J : Set ℝ} {p c : ℝ}

theorem Sections.scale (s : Sections B J) (N : ℕ) :
    Sections (magnify B N) ((fun t => step N * t) ⁻¹' J) := by
  refine ⟨s.isOpen.preimage (by fun_prop),?_,fun _ ht => s.body _ ht,?_⟩
  · intro x hx y hy a b ha hb hab
    change step N * (a * x + b * y) ∈ J
    rw [show step N * (a*x + b*y) = a • (step N*x) + b • (step N*y) by
      simp only [smul_eq_mul]; ring]
    exact s.convex hx hy ha hb hab
  · intro x hx y hy u hu v hv a b ha hb hab
    unfold magnify
    rw [show step N * (a*x + b*y) = a*(step N*x) + b*(step N*y) by ring]
    exact s.interp _ hx _ hy u hu v hv _ _ ha hb hab

theorem Sections.quad_deriv (s : Sections B J) {t : ℝ} (ht : t ∈ J) {C' : Mat h}
    (hd : ∀ i j, HasDerivAt (fun y => cov (B y) i j) (C' i j) t) (M : Mat h) :
    HasDerivAt (fun y => avg (B y) (quad M)) (M*C').trace t := by
  have h : HasDerivAt (fun y => (M * cov (B y)).trace) (M*C').trace t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hd j i).const_mul (M i j)
  apply h.congr_of_eventuallyEq
  filter_upwards [s.isOpen.mem_nhds ht] with y hy
  exact Weight.avg_quad (s.body _ hy) M

theorem Sections.bound_eventually (s : Sections B J) (h₀ : 0 ∈ J) (hh : 1 ≤ h)
    (raw : Amplify.RawVariance) (marg : Marginals) {L : ℝ} (hL : 0 < L)
    (p : ℝ) (M : Mat h) (hM : M.IsSymm) :
    ∀ᶠ N in atTop, Amplify.Bound (magnify B N) (window L) (p*step N) N M := by
  filter_upwards [shrink (s.isOpen.mem_nhds h₀) L, eventually_ge_atTop 1] with N hN hn
  have sc := s.scale N
  have hg : IsCompact (Amplify.graph (magnify B N) (window L)) := by
    have hw : window L = Icc (0-L) (0+L) := by simp [window]
    rw [hw]
    exact sc.graph_compact hL (by rw [← hw]; exact fun _ hu => hN _ hu)
  have hb : ∀ u ∈ window L, Body (magnify B N u) := fun u hu => s.body _ (hN u hu)
  apply Amplify.finite_Icc raw hh hn (by linarith : -L < L) hg hb _ M hM
  apply marg _ _ (convex_Icc ..) isCompact_Icc hg hb
  exact fun u hu v hv => sc.interp u (hN u hu) v (hN v hv)

theorem Sections.test (s : Sections B J) (h₀ : 0 ∈ J) (hh : 1 ≤ h)
    (raw : Amplify.RawVariance) (marg : Marginals)
    (hex : Expansion (fun y => Real.log (volume.real (B y))) 0 p (-c))
    (hc : 0 ≤ c) (M : Mat h) (hM : M.IsSymm) {d : ℝ}
    (hd : HasDerivAt (fun y => avg (B y) (quad M)) d 0) :
    let A := M * cov (B 0)
    let E := 5.49 * (A*A).trace - variance (B 0) (quad M)
    0 ≤ E ∧ d^2 ≤ E*c := by
  have hJ : ∀ᶠ y in 𝓝 0, y ∈ J := s.isOpen.mem_nhds h₀
  have hall (L : ℝ) (hl : 0 < L) :
      variance (B 0) (quad M) + d^2 * second c L ≤
      5.49 * (M * cov (B 0) * (M * cov (B 0))).trace := by
    have hw : Controlled L (density (fun y => volume.real (B y)) p) (gauss c) :=
      density_limit (hJ.mono fun y hy => (s.body y hy).vol_pos)
        (hJ.mono fun _ hy => s.vol hy) hex
    exact limit_test hl M (s.body _ h₀).vol_pos hw
      (hJ.mono fun y hy => s.var hy (Weight.cont_quad M))
      (fun i j => hJ.mono fun y hy => s.average hy (f := fun x => x i * x j) (by fun_prop))
      (hJ.mono fun y hy => s.average hy (Weight.cont_quad M)) hd
      (s.bound_eventually h₀ hh raw marg hl p M hM)
  have hv := all_windows hc hall
  exact ⟨sub_nonneg.mpr hv.1,hv.2⟩

end DriftProof

end Stationary
