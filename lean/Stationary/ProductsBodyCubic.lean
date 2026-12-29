-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.ProductsBodySlices

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Segments Segments.Chord Segments.Chord.Geometry

namespace Stationary.Products
variable {n : ℕ} {V : Set (Vec n)} {w : Vec n} {b : ℝ}

/-- Quadratic coefficient after dividing three times the moment by the initial volume. -/
def momentTerm (a h p x y t : ℝ) := h + t * p + t^2 * (3+a*t) * x * y

/-- Contribution of opposite slices. The shifts of the two coordinates are
`z*i+c*x` and `z*j+c*y` respectively. -/
def density (a h p x y i j z c d : ℝ) :=
  momentTerm a h p x y d + 3 * (1 + a*d) * (z*i+c*x) * (z*j+c*y)

def AffineFn (f : ℝ → ℝ) := ∃ a b : ℝ, ∀ z : ℝ, f z = a + b*z

def CubicFn (f : ℝ → ℝ) :=
  ∃ a b c d : ℝ, ∀ z : ℝ, f z = a + b*z + c*z^2 + d*z^3

theorem AffineFn.cubic {f : ℝ → ℝ} (hf : AffineFn f) : CubicFn f := by
  obtain ⟨a,b,h⟩ := hf
  exact ⟨a,b,0,0,fun z => by simp [h]⟩

theorem AffineFn.triple {f g h : ℝ → ℝ} (hf : AffineFn f) (hg : AffineFn g) (hh : AffineFn h) :
    CubicFn (fun z => f z * g z * h z) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨x,y,hh⟩ := hh
  refine ⟨a*c*x, (a*d+b*c)*x+a*c*y, b*d*x+(a*d+b*c)*y, b*d*y, ?_⟩
  intro z
  simp only [hf,hg,hh]
  ring

theorem CubicFn.add {f g : ℝ → ℝ} (hf : CubicFn f) (hg : CubicFn g) :
    CubicFn (fun z => f z + g z) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  obtain ⟨u,v,x,y,hg⟩ := hg
  refine ⟨a+u,b+v,c+x,d+y,?_⟩
  intro z
  simp only [hf,hg]
  ring

theorem CubicFn.simpson {f : ℝ → ℝ} (hf : CubicFn f) (l r : ℝ) :
    (∫ z in l..r, f z) = (r-l)/6 * (f l + 4*f ((l+r)/2) + f r) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  simp only [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow, smul_eq_mul]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem cubic_density (a h p x y i j : ℝ) {c d : ℝ → ℝ} (hc : AffineFn c) (hd : AffineFn d) :
    CubicFn (fun z => density a h p x y i j z (c z) (d z)) := by
  obtain ⟨u,v,hc⟩ := hc
  obtain ⟨r,s,hd⟩ := hd
  have h1 : AffineFn (fun z => h + d z * p) :=
    ⟨h+r*p,s*p,fun z => by simp only [hd]; ring⟩
  have h2 : AffineFn (fun z => (3+a*d z)*x*y) :=
    ⟨(3+a*r)*x*y,a*s*x*y,fun z => by simp only [hd]; ring⟩
  have h3 : AffineFn (fun z => 3 * (1 + a*d z)) :=
    ⟨3*(1+a*r),3*a*s,fun z => by simp only [hd]; ring⟩
  have h4 : AffineFn (fun z => z*i + c z*x) := ⟨u*x,i+v*x,fun z => by simp only [hc]; ring⟩
  have h5 : AffineFn (fun z => z*j + c z*y) := ⟨u*y,j+v*y,fun z => by simp only [hc]; ring⟩
  have ha : AffineFn d := ⟨r,s,hd⟩
  convert (h1.cubic.add (ha.triple ha h2)).add (h3.triple h4 h5) using 1
  funext z
  unfold density momentTerm
  ring

set_option maxHeartbeats 1000000 in
/-- Both cases, volume and each second moment, reduce to this one polynomial identity. -/
theorem integrate_density (v a h p x y i j b : ℝ) :
    (∫ z in (0 : ℝ)..(1-b), 2*v * density a h p x y i j z 0 b) +
    (∫ z in (1-b)..(1+b), 2*v * density a h p x y i j z ((b+z-1)/2) ((1+b-z)/2)) =
    2*v * momentTerm (a+1) (h+i*j) (h+p+(a+3)*i*j) (x+i) (y+j) b := by
  have hc := cubic_density a h p x y i j (c := fun _ => 0) (d := fun _ => b)
    ⟨0,0,by simp⟩ ⟨b,0,by simp⟩
  have ho := cubic_density a h p x y i j (c := fun z => (b+z-1)/2) (d := fun z => (1+b-z)/2)
    ⟨(b-1)/2,1/2,fun z => by ring⟩ ⟨(1+b)/2,-1/2,fun z => by ring⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hc.simpson, ho.simpson]
  unfold density momentTerm
  ring

theorem integral_strip_short (hv : Body V) (w : Vec n) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {f : Vec (n+1) → ℝ} (hf : Continuous f)
    {v a h p x y i j : ℝ}
    (hpair : ∀ z c d : ℝ, 0 ≤ d → pair V w f z c d = 2*v * density a h p x y i j z c d) :
    (∫ p in strip V w b, f p) =
      2*v * momentTerm (a+1) (h+i*j) (h+p+(a+3)*i*j) (x+i) (y+j) b := by
  rw [integral_pair hv w hb hb' hf, ← integrate_density]
  congr 1
  · apply intervalIntegral.integral_congr
    intro z _
    exact hpair _ _ _ hb
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith)]
    intro z hz
    exact hpair _ _ _ (by linarith [hz.2])

end Stationary.Products
