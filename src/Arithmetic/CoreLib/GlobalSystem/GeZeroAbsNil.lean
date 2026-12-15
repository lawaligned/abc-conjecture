module

public import Arithmetic.CoreLib.GlobalSystem.SubSumLog
public import Arithmetic.CoreLib.GlobalSystem.AuxSymmEq

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
open NSActOnCast2
variable {A : GlobalSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem AbsNilFintype.aux2 {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.AbsNilFintype ι S a 0 X y)
    (e : ι ≃ κ) (hT : GlobalSystem.aux21 e S = T) (hb : ∀ i, b (e i) = a i) : A.AbsNilFintype κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.aux21 e
  rwa [hT, hab] at h'

theorem sumPrimes_eqInl_le_sumPrimes_eqInl_aux (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.sumPrimesOfReal (eqInlOne ι κ) S ≤
      A.sumPrimesOfReal (eqInlOne (ι ⊕ μ) (κ ⊕ ν)) (aux21 (Equiv.sumSumSumComm ι κ μ ν) (aux51 S (aux51 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [eqInl_eq_fromBlocks_eqInl, relIncl_submatrix_symm_aux, relIncl_fromBlocks_zero_aux]
  exact le_self_add

theorem AbsNilFintype.add_sumPrimes_eqInl_add_le_and_absNil {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.AbsNilFintype (κ ⊕ ν) (aux51 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.AbsNilFintype (ι ⊕ μ) (aux51 (aux50 S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.sumPrimesOfReal (eqInlOne ι κ) S + X ≤ X'' ∧ A.AbsNilFintype ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (aux51 S (aux51 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← aux379 (V := T)] at h'
  rw [← aux_sumSumSumComm_aux_eq_aux (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.add_sumPrimes_eqInl_add h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact sumPrimes_eqInl_le_sumPrimes_eqInl_aux S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.aux2 (Equiv.sumSumSumComm ι κ μ ν).symm (aux_symm_eq rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def GeZeroAbsNil (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.AbsNilFintype ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.AbsNilFintype κ T b 0 X' y'

namespace GeZeroAbsNil
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.GeZeroAbsNil S a T b d) (hd : d' ≤ d) : A.GeZeroAbsNil S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.GeZeroAbsNil S a T b d) (h' : A.GeZeroAbsNil T b V c d') : A.GeZeroAbsNil S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', x2⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, x2⟩

theorem aux2 (e : ι ≃ κ) (hT : aux21 e S = T) (hb : ∀ i, b (e i) = a i) : A.GeZeroAbsNil S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.aux2 e hT hb⟩

theorem eq520 : A.GeZeroAbsNil (aux51 (aux51 S T) V) (Sum.elim (Sum.elim a b) c)
    (aux51 S (aux51 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  aux2 (Equiv.sumAssoc ι κ μ) aux_sumAssoc_aux_eq_aux (by rintro ((i | i) | i) <;> rfl)

theorem geZero_aux_elim_aux : A.GeZeroAbsNil (aux51 S (aux51 T V)) (Sum.elim a (Sum.elim b c))
    (aux51 (aux51 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  aux2 (Equiv.sumAssoc ι κ μ).symm (aux_symm_eq aux_sumAssoc_aux_eq_aux) (by rintro (i | i | i) <;> rfl)

theorem swap : A.GeZeroAbsNil (aux51 S (aux51 T V)) (Sum.elim a (Sum.elim b c))
    (aux51 T (aux51 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  aux2 (eqElimInrCompInl ι κ μ) aux_eqElim_aux_eq_aux (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : aux21 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.GeZeroAbsNil (aux51 S V) (Sum.elim a c) (aux51 T V) (Sum.elim b c) 0 :=
  aux2 (e.sumCongr (Equiv.refl μ)) (by rw [aux_sumCongr_aux_eq_aux, hT, aux_refl_eq])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : aux21 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.GeZeroAbsNil (aux51 V S) (Sum.elim c a) (aux51 V T) (Sum.elim c b) 0 :=
  aux2 ((Equiv.refl μ).sumCongr e) (by rw [aux_sumCongr_aux_eq_aux, hT, aux_refl_eq])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.GeZeroAbsNil S a S a' (α * FinSystem.dimOf S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem sub_sumLog {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.GeZeroAbsNil (aux51 (aux23 g S) V) (Sum.elim b c) (aux51 (aux51 S ⊥) V) (Sum.elim (Sum.elim a b) c) (-sumLogOne g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.sub_sumLog hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.GeZeroAbsNil (aux51 (flat Q) V) (Sum.elim 0 c) (aux51 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := AbsNilFintype.mul_dimOf (aux51 (aux50 Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.add_sumPrimes_eqInl_add_le_and_absNil h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.aux2
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [aux_sumCongr_aux_eq_aux, aux_refl_eq, aux_trans_eq_aux, aux_sumComm_aux_eq_aux, aux_sumEmpty_aux_eq]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem aux50 (Q : A.M.Sub (ι ⊕ κ)) : A.GeZeroAbsNil (aux51 (aux50 Q) V) (Sum.elim 0 c) (aux51 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := AbsNilFintype.mul_dimOf (aux51 (GlobalSystem.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.add_sumPrimes_eqInl_add_le_and_absNil hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.aux2
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [aux_sumCongr_aux_eq_aux, aux_refl_eq, aux_sumEmpty_aux_eq]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end GeZeroAbsNil

theorem sumMul_elim_eq_sumMul (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.sumMulDimOf (Sum.elim U U') (Sum.elim a a') = A.sumMulDimOf U a + A.sumMulDimOf U' a' := by
  simp [sumMulDimOf, Fintype.sum_sum_type]

theorem sumMul_comp_eq_sumMul (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.sumMulDimOf (U ∘ e) (a ∘ e) = A.sumMulDimOf U a :=
  e.sum_comp fun j => a j * FinSystem.dimOf (U j) + Real.binEntropy (FinSystem.dimOf (U j))

theorem sumMul_eq_gt_bot (a : ι → ℝ) : A.sumMulDimOf (fun _ => ⊥) a = 0 := by
  simp [sumMulDimOf, FinSystem.dimOf_bot_sub_eq]

theorem sumMul_eq_zero [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.sumMulDimOf U a = 0 := by
  simp [sumMulDimOf]

end GlobalSystem
end CoreLib
