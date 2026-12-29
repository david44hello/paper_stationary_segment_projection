-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Stationary.AmplifyDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Segments
namespace Stationary.Amplify

variable {h N : ℕ}

/-- Flatten the N blocks in the same order as the marginal. -/
def pack (N h : ℕ) : (Fin N → Vec h) ≃ᵐ Vec (N*h) where
  toFun z k := z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun := blocks
  left_inv z := by funext i j; simp [blocks]
  right_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  measurable_toFun := by
    apply Measurable.of_eval
    intro k
    exact (measurable_pi_apply (finProdFinEquiv.symm k).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm k).1)
  measurable_invFun := by change Measurable (blocks (N := N) (h := h)); unfold blocks; fun_prop

@[simp] theorem blocks_pack (z : Fin N → Vec h) : blocks (pack N h z) = z :=
  (pack N h).symm_apply_apply z

theorem continuous_pack (N h : ℕ) : Continuous (pack N h) := by
  apply continuous_pi
  intro i
  exact (continuous_apply (finProdFinEquiv.symm i).2).comp
    (continuous_apply (finProdFinEquiv.symm i).1)

theorem continuous_block (i : Fin N) : Continuous (fun x : Vec (N*h) => blocks x i) := by
  unfold blocks
  fun_prop

theorem preserving_pack (N h : ℕ) : MeasurePreserving (pack N h) where
  measurable := (pack N h).measurable
  map_eq := by
    symm
    apply Measure.pi_eq
    intro s hs
    have pre : pack N h ⁻¹' univ.pi s =
        univ.pi (fun i : Fin N => univ.pi (fun j : Fin h => s (finProdFinEquiv (i,j)))) := by
      ext z
      simp only [mem_preimage, mem_univ_pi]
      constructor
      · intro hz i j
        have hm := hz (finProdFinEquiv (i,j))
        change blocks (pack N h z) i j ∈ _ at hm
        rwa [blocks_pack] at hm
      · intro hz k
        obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
        change blocks (pack N h z) i j ∈ _
        rw [blocks_pack]; exact hz i j
    rw [Measure.map_apply (pack N h).measurable (MeasurableSet.univ_pi hs), pre,
      volume_pi_pi, ← (finProdFinEquiv (m := N) (n := h)).prod_comp (fun k => volume (s k)),
      Fintype.prod_prod_type]
    simp_rw [volume_pi_pi]

def repeatSet (K : Set (Vec h)) (N : ℕ) : Set (Vec (N*h)) := {x | ∀ i, blocks x i ∈ K}

theorem pre_repeat (K : Set (Vec h)) (N : ℕ) :
    pack N h ⁻¹' repeatSet K N = univ.pi (fun _ => K) := by
  ext z
  simp [repeatSet]

theorem compact_repeat {K : Set (Vec h)} (hK : IsCompact K) (N : ℕ) :
    IsCompact (repeatSet K N) := by
  rw [← image_preimage_eq (repeatSet K N) (pack N h).surjective, pre_repeat]
  exact (isCompact_univ_pi (fun _ => hK)).image (continuous_pack N h)

variable {K : Set (Vec h)}

theorem vol_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK.full).ne'
    hK.compact.measure_lt_top.ne

theorem avg_one (hK : Body K) : avg K (fun _ => 1) = 1 := by
  simp [avg, (vol_pos hK).ne']

/-- Conditional independence of arbitrary functions of separate blocks. -/
theorem product (hK : Body K) (f : Fin N → Vec h → ℝ) :
    (∫ x in repeatSet K N, ∏ i, f i (blocks x i)) =
      volume.real K ^ N * ∏ i, avg K (f i) := by
  rw [← (preserving_pack N h).setIntegral_preimage_emb (pack N h).measurableEmbedding,
      pre_repeat, volume_pi, Measure.restrict_pi_pi]
  simp only [blocks_pack]
  rw [integral_fintype_prod_eq_prod]
  simp only [avg, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_div_cancel₀ _ (pow_ne_zero N (vol_pos hK).ne')).symm

theorem repeat_volume (hK : Body K) (N : ℕ) :
    (∫ _ in repeatSet K N, (1 : ℝ)) = volume.real K ^ N := by
  simpa only [avg_one hK, Finset.prod_const_one, mul_one] using
    product hK (fun (_ : Fin N) _ => 1)

def oneFactor (i : Fin N) (f : Vec h → ℝ) (k : Fin N) : Vec h → ℝ := fun z =>
  if k = i then f z else 1

theorem prod_factor (i : Fin N) (f : Vec h → ℝ) (x : Vec (N*h)) :
    ∏ k, oneFactor i f k (blocks x k) = f (blocks x i) := by
  simp [oneFactor]

theorem prod_factor_avg (hK : Body K) (i : Fin N) (f : Vec h → ℝ) :
    ∏ k, avg K (oneFactor i f k) = avg K f := by
  have he (k) : avg K (oneFactor i f k) = if k = i then avg K f else 1 := by
    unfold oneFactor
    by_cases hk : k = i <;> simp [hk, avg_one hK]
  simp_rw [he]
  simp

theorem one_block (hK : Body K) (i : Fin N) (f : Vec h → ℝ) :
    (∫ x in repeatSet K N, f (blocks x i)) = volume.real K ^ N * avg K f := by
  simpa only [prod_factor, prod_factor_avg hK] using product hK (oneFactor i f)

theorem two_blocks (hK : Body K) {i j : Fin N} (hij : i ≠ j) (f g : Vec h → ℝ) :
    (∫ x in repeatSet K N, f (blocks x i) * g (blocks x j)) =
      volume.real K ^ N * (avg K f * avg K g) := by
  have he (k) : avg K (fun z => oneFactor i f k z * oneFactor j g k z) =
      avg K (oneFactor i f k) * avg K (oneFactor j g k) := by
    unfold oneFactor
    by_cases hi : k = i
    · simp [hi, hij, avg_one hK]
    · by_cases hj : k = j <;> simp [hi, hj, hij.symm, avg_one hK]
  simpa only [Finset.prod_mul_distrib, prod_factor, he, prod_factor_avg hK] using
    product hK (fun k z => oneFactor i f k z * oneFactor j g k z)

theorem avg_coordinate (hK : Body K) (i : Fin h) : avg K (fun z => z i) = 0 := by
  have hp : (fun z : Vec h => -z) ⁻¹' K = K := Set.ext fun z => (hK.symm z).symm
  have he := (Measure.measurePreserving_neg (volume : Measure (Vec h))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Vec h)).measurableEmbedding (fun z => z i) K
  simp only [hp, Pi.neg_apply, integral_neg] at he
  unfold avg
  rw [show (∫ z in K, z i) = 0 by linarith, zero_div]

end Stationary.Amplify
