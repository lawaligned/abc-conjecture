module

public import Arithmetic.CoreLib.GlobalSystem.GeZeroAbsNil

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
open NSActOnCast2
variable {A : GlobalSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def ExistsFintypeImpSubUnit (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.fn143) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.GeZeroAbsNil (aux51 S S') (Sum.elim 0 a') (aux51 (ProjLine.boxProd U) S') (Sum.elim a₀ a') (A.sumMulDimOf U a₀ - B)

namespace ExistsFintypeImpSubUnit
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem aux29 {U : A.M.Sub Unit} (hU : U ∈ A.fn143) : A.ExistsFintypeImpSubUnit U (A.sumMulDimOf (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [boxProd_unit_eq_gt_eq, sub_self]
  exact GeZeroAbsNil.aux2 (Equiv.refl _) aux_refl_eq fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.ExistsFintypeImpSubUnit S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [sumMul_eq_zero, sub_self, eq250 (ProjLine.boxProd _) S]
  exact GeZeroAbsNil.aux2 (Equiv.refl _) aux_refl_eq fun _ => rfl

theorem existsFintype2 (h : A.ExistsFintypeImpSubUnit S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.GeZeroAbsNil (aux51 T S') (Sum.elim 0 a') (aux51 S S') (Sum.elim 0 a') 0) : A.ExistsFintypeImpSubUnit T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem aux21 (h : A.ExistsFintypeImpSubUnit S B) (e : ι ≃ κ) : A.ExistsFintypeImpSubUnit (aux21 e S) B :=
  h.existsFintype2 fun _ _ => GeZeroAbsNil.left e.symm (aux_symm_eq rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.ExistsFintypeImpSubUnit Q B) : A.ExistsFintypeImpSubUnit (flat Q) B := h.existsFintype2 fun _ _ => GeZeroAbsNil.flat Q

theorem aux50 {Q : A.M.Sub (ι ⊕ κ)} (h : A.ExistsFintypeImpSubUnit Q B) : A.ExistsFintypeImpSubUnit (aux50 Q) B := h.existsFintype2 fun _ _ => GeZeroAbsNil.aux50 Q

theorem aux51 (h : A.ExistsFintypeImpSubUnit S B) (h' : A.ExistsFintypeImpSubUnit T B') : A.ExistsFintypeImpSubUnit (aux51 S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [boxProd_elim_eq_aux_boxProd, sumMul_elim_eq_sumMul, ← Sum.elim_zero_zero]
  refine ((((GeZeroAbsNil.eq520.trans (h _ _)).trans GeZeroAbsNil.swap).trans (h' _ _)).trans GeZeroAbsNil.geZero_aux_elim_aux).mono ?_
  linarith

theorem aux10 (h : A.ExistsFintypeImpSubUnit S B) (n : ℕ) : A.ExistsFintypeImpSubUnit (aux10 n S) (n * B) := by
  induction n with
  | zero => simpa using empty (GlobalSystem.aux10 0 S)
  | succ n ih =>
    rw [← aux_eqElim_aux_eq, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.aux51 ih).aux21 _

theorem aux23 (h : A.ExistsFintypeImpSubUnit S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.ExistsFintypeImpSubUnit (aux23 g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -sumLogOne g - r * FinSystem.dimOf S + (A.sumMulDimOf U a - B) + r * FinSystem.dimOf (ProjLine.boxProd U)
  refine ⟨A.sumMulDimOf U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.bot_mem2⟩,
    fun V c => ?_⟩
  have gate : A.GeZeroAbsNil (GlobalSystem.aux51 (GlobalSystem.aux23 g S) V) (Sum.elim 0 c) (GlobalSystem.aux51 S (GlobalSystem.aux51 ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-sumLogOne g + 0) :=
    (GeZeroAbsNil.sub_sumLog hg fun k i _ => by simpa using hr (k, i)).trans GeZeroAbsNil.eq520
  have down : A.GeZeroAbsNil (GlobalSystem.aux51 S (GlobalSystem.aux51 (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    GeZeroAbsNil.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.GeZeroAbsNil (GlobalSystem.aux51 (ProjLine.boxProd U) (GlobalSystem.aux51 (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    GeZeroAbsNil.shift r (by rintro (i | i | i) <;> simp)
  rw [boxProd_elim_eq_aux_boxProd, boxProd_eq_gt_bot_sub_unit_eq]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans GeZeroAbsNil.geZero_aux_elim_aux).mono (le_of_eq ?_)
  simp only [d, FinSystem.dimOf_oplus_sub_eq]
  ring

theorem bound (h : A.ExistsFintypeImpSubUnit S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.fn143) {c : μ → ℝ} {X y}
    (hc : A.AbsNilFintype (ι ⊕ μ) (GlobalSystem.aux51 S (ProjLine.boxProd V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.sumMulDimOf V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← boxProd_elim_eq_aux_boxProd] at hc'
  obtain ⟨hX', hle⟩ := hc'.le_add9 (Sum.forall.2 ⟨hU, hV⟩)
  rw [sumMul_elim_eq_sumMul] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem sumPrimes_eqInl_ne {Q : A.M.Sub (ι ⊕ κ)} (h : A.ExistsFintypeImpSubUnit Q B) : A.sumPrimesOfReal (eqInlOne ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := AbsNilFintype.mul_dimOf (GlobalSystem.flat Q) 0
  obtain ⟨X, h₀⟩ := AbsNilFintype.mul_dimOf (GlobalSystem.aux50 Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.add_sumPrimes_eqInl_add h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.aux2 (T := GlobalSystem.aux51 Q (ProjLine.boxProd (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (aux_symm_eq aux_sumEmpty_aux_eq) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end ExistsFintypeImpSubUnit

theorem existsFintype4 {S : A.M.Sub ι} (h : A.Struct70 S) : ∃ B, A.ExistsFintypeImpSubUnit S B := by
  refine aux288 (P := fun ι _ S => ∃ B, A.ExistsFintypeImpSubUnit S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, ExistsFintypeImpSubUnit.aux29 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.aux51 h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.aux21 e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.aux23 hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.aux50⟩

theorem sumPrimes_le_sumPrimes_eqInl [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.sumPrimesOfReal t S ≤ A.sumPrimesOfReal (eqInlOne κ ι) (aux23 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := relIncl_mul_le_relIncl ℓ (eqInlOne κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [eqInl_mul_fromRows_one, relIncl_eq_zero ℓ split, add_zero] at this

end GlobalSystem
end CoreLib
