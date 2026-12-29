-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stationary.Drift

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Segments
namespace Stationary

namespace DriftProof

open Real Amplify

def lengthFactor (k d : ℝ) := if k = 0 then d else 1 - exp (-|k| * d)
def peak (k u v : ℝ) := if 0 < k then v else u
def scale (k : ℝ) := if k = 0 then (1:ℝ) else |k|
def integralExp (k u v : ℝ) := ∫ y in Icc u v, exp (k*y)

theorem length_pos (k : ℝ) {d : ℝ} (hd : 0 < d) : 0 < lengthFactor k d := by
  by_cases hk : k = 0
  · simpa [lengthFactor,hk] using hd
  simpa [lengthFactor,hk] using
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
      (abs_pos.mpr hk)) hd))

theorem scale_pos (k : ℝ) : 0 < scale k := by
  unfold scale; split_ifs with hk
  · exact zero_lt_one
  exact abs_pos.mpr hk

theorem interval_exp (k : ℝ) {u v : ℝ} (huv : u ≤ v) :
    integralExp k u v = exp (k * peak k u v) * lengthFactor k (v-u) / scale k := by
  by_cases hk : k = 0
  · simp [hk,integralExp,lengthFactor,scale,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr huv)]
  have hd (x : ℝ) : HasDerivAt (fun y => exp (k*y)/k) (exp (k*x)) x := by
    convert (((hasDerivAt_id' x).const_mul k).exp.div_const k) using 1
    simp [hk]
  rw [integralExp,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun y => exp (k*y))
      (fun y _ => hd y) ((by fun_prop : Continuous (fun y => exp (k*y))).intervalIntegrable _ _)]
  simp only [scale,lengthFactor,hk,↓reduceIte,peak]
  split_ifs with h
  · rw [abs_of_pos h,mul_sub,mul_one,← Real.exp_add,
      show k*v + -k*(v-u) = k*u by ring,sub_div]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hk),neg_neg,mul_sub,mul_one,← Real.exp_add,
      show k*u + k*(v-u) = k*v by ring,div_neg,neg_div', neg_sub,sub_div]

theorem interval_exp_pos (k : ℝ) {u v : ℝ} (huv : u < v) : 0 < integralExp k u v := by
  rw [interval_exp k huv.le]
  exact div_pos (mul_pos (exp_pos _) (length_pos _ (sub_pos.mpr huv))) (scale_pos _)

theorem interval_log (k : ℝ) {u v : ℝ} (huv : u < v) :
    log (integralExp k u v) = k * peak k u v + log (lengthFactor k (v-u)) - log (scale k) := by
  have hw := length_pos k (sub_pos.mpr huv)
  rw [interval_exp k huv.le, Real.log_div (mul_pos (exp_pos _) hw).ne' (scale_pos k).ne',
    Real.log_mul (exp_pos _).ne' hw.ne',Real.log_exp]

theorem concavity_length (k : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    a * log (lengthFactor k x) + b * log (lengthFactor k y) ≤
      log (lengthFactor k (a*x+b*y)) := by
  have h₁ := length_pos k hx
  have h₂ := length_pos k hy
  have hc : a * lengthFactor k x + b * lengthFactor k y ≤ lengthFactor k (a*x+b*y) := by
    by_cases hk : k = 0
    · simp [lengthFactor,hk]
    simp only [lengthFactor,hk,↓reduceIte]
    have hh := convexOn_exp.2 (mem_univ (-|k| * x)) (mem_univ (-|k| * y)) ha hb hab
    simp only [smul_eq_mul] at hh
    rw [show -|k| * (a*x+b*y) = a*(-|k| * x)+b*(-|k| * y) by ring]
    linarith only [hab,hh]
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 (show _ ∈ Ioi (0:ℝ) from h₁)
    (show _ ∈ Ioi (0:ℝ) from h₂) ha hb hab
  exact le_trans hj (Real.log_le_log (convex_Ioi (0:ℝ) h₁ h₂ ha hb hab) hc)

theorem interval_mix (k : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    {u v x y : ℝ} (huv : u < v) (hxy : x < y) :
    a * log (integralExp k u v) + b * log (integralExp k x y) ≤
      log (integralExp k (a*u+b*x) (a*v+b*y)) := by
  have hmix : a*u+b*x < a*v+b*y := by
    rcases ha.eq_or_lt with ha | ha
    · rw [← ha,zero_add] at hab
      simpa [← ha,hab] using hxy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left huv ha)
      (mul_le_mul_of_nonneg_left hxy.le hb)
  rw [interval_log _ huv,interval_log _ hxy,interval_log _ hmix,
    show a*v+b*y-(a*u+b*x) = a*(v-u)+b*(y-x) by ring,
    show peak k (a*u+b*x) (a*v+b*y) = a * peak k u v + b * peak k x y by
      unfold peak; split <;> rfl]
  linarith only [congrArg (fun z => z * log (scale k)) hab,
    concavity_length k ha hb hab (sub_pos.mpr huv) (sub_pos.mpr hxy)]

variable {h N : ℕ} {D : ℝ → Set (Vec h)} {I : Set ℝ} {s : ℝ}

theorem fiber_mix (hi : Convex ℝ I) (hs : Interpolates D I) {x y : Vec (N*h)}
    {u v : ℝ} (hu : u ∈ fiber D I N x) (hv : v ∈ fiber D I N y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a*u+b*v ∈ fiber D I N (a • x + b • y) :=
  ⟨hi hu.1 hv.1 ha hb hab, fun i => hs u hu.1 v hv.1 _ (hu.2 i) _ (hv.2 i) _ _ ha hb hab⟩

theorem positive_interval (hi : Convex ℝ I) (hI : IsCompact I)
    (hg : IsCompact (graph D I)) (hs : Interpolates D I)
    {x : Vec (N*h)} (hx : 0 < marginal D I s N x) :
    ∃ u v : ℝ, u < v ∧ fiber D I N x = Icc u v := by
  have hf : Convex ℝ (fiber D I N x) := by
    intro u hu v hv a b ha hb hab
    have hm := fiber_mix hi hs hu hv ha hb hab
    rw [← add_smul,hab,one_smul] at hm
    exact hm
  have hc := hI.of_isClosed_subset (closed_fiber hI hg x) (fun _ hy => hy.1)
  have hn : (fiber D I N x).Nonempty := by
    by_contra h
    simp [marginal,not_nonempty_iff_eq_empty.mp h] at hx
  have he := eq_Icc_of_connected_compact ⟨hn, hf.isPreconnected⟩ hc
  refine ⟨_,_,?_,he⟩
  obtain ⟨z,hz⟩ := hn
  have hle := (csInf_le hc.bddBelow hz).trans (le_csSup hc.bddAbove hz)
  exact hle.lt_of_ne fun heq => by
    unfold marginal at hx
    rw [he,heq,Icc_self] at hx
    simp at hx

theorem marginal_mix (hi : Convex ℝ I) (hI : IsCompact I)
    (hg : IsCompact (graph D I)) (hs : Interpolates D I)
    {x y : Vec (N*h)} (hx : 0 < marginal D I s N x) (hy : 0 < marginal D I s N y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    0 < marginal D I s N (a • x + b • y) ∧
      a * log (marginal D I s N x) + b * log (marginal D I s N y) ≤
        log (marginal D I s N (a • x + b • y)) := by
  obtain ⟨u,v,h1,he⟩ := positive_interval hi hI hg hs hx
  obtain ⟨r,t,h2,hf⟩ := positive_interval hi hI hg hs hy
  let z := a • x + b • y
  let k := -(N:ℝ)*s
  have hm : a*u+b*r < a*v+b*t := by
    rcases ha.eq_or_lt with ha | ha
    · rw [← ha,zero_add] at hab
      simpa [← ha,hab] using h2
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha)
      (mul_le_mul_of_nonneg_left h2.le hb)
  have sub : Icc (a*u+b*r) (a*v+b*t) ⊆ fiber D I N z := by
    have hc : Convex ℝ (fiber D I N z) := by
      intro p hp q hq α β hα hβ hsum
      have h := fiber_mix hi hs hp hq hα hβ hsum
      rw [← add_smul,hsum,one_smul] at h
      exact h
    have hu := fiber_mix hi hs (show u ∈ fiber D I N x by rw [he]; exact left_mem_Icc.mpr h1.le)
      (show r ∈ fiber D I N y by rw [hf]; exact left_mem_Icc.mpr h2.le) ha hb hab
    have hv := fiber_mix hi hs (show v ∈ fiber D I N x by rw [he]; exact right_mem_Icc.mpr h1.le)
      (show t ∈ fiber D I N y by rw [hf]; exact right_mem_Icc.mpr h2.le) ha hb hab
    exact hc.ordConnected.out hu hv
  have hfin : IntegrableOn (tilt s N) (fiber D I N z) :=
    (tilt_cont s N).continuousOn.integrableOn_compact
      (hI.of_isClosed_subset (closed_fiber hI hg z) (fun _ hw => hw.1))
  have hle : integralExp k (a*u+b*r) (a*v+b*t) ≤ marginal D I s N z :=
    setIntegral_mono_set hfin (Eventually.of_forall fun _ => (tilt_pos _ _ _).le)
      sub.eventuallySubset
  have hp := interval_exp_pos k hm
  refine ⟨hp.trans_le hle,?_⟩
  rw [marginal,he,marginal,hf]
  exact (interval_mix k ha hb hab h1 h2).trans (Real.log_le_log hp hle)

/-- In one parameter, compact interpolation fibers reduce marginal
log-concavity to the explicit integral of a single exponential. -/
theorem marginals : Marginals := by
  intro h D I hi hI hg _ hs s N
  constructor
  · exact fun _ hx _ hy _ _ ha hb hab => (marginal_mix hi hI hg hs hx hy ha hb hab).1
  exact fun _ hx _ hy _ _ ha hb hab => (marginal_mix hi hI hg hs hx hy ha hb hab).2

end DriftProof

end Stationary
