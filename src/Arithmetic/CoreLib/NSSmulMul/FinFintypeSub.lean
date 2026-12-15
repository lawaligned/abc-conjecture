module

public import Arithmetic.CoreLib.NSSmulMul.AppStructAppWordStruct
public import Arithmetic.CoreLib.GlobalSystem.SubWordMatrix

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSSmulMul
open GlobalSystem

variable {A : GlobalSystem} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem sumLog_smul_eq_sumLog {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : sumLogOne (q • g) = sumLogOne g := by
  simp [sumLogOne, hq]

theorem sumLog_submatrix_eq_sumLog (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : sumLogOne (g.submatrix f id) = sumLogOne g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem sumLog_fromRows_eq_sumLog_add_sumLog (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    sumLogOne (Matrix.fromRows g g') = sumLogOne g + sumLogOne g' := by
  simp only [sumLogOne, Fintype.sum_sum_type]; rfl

theorem sumLog_fromBlocks_zero_eq (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    sumLogOne (Matrix.fromBlocks g 0 0 g') = sumLogOne g + sumLogOne g' := by
  simp [sumLogOne, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem sumLog_one_matrix_eq [DecidableEq ι] : sumLogOne (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [sumLogOne, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem injective_one_matrix_mulVec [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure FinFintypeSub (A : GlobalSystem) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [field160 : Fintype κ₁]
  [field158 : Fintype κ₂]
  S : A.M.Sub ι
  word : A.Struct70 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] FinFintypeSub.fin FinFintypeSub.field160 FinFintypeSub.field158

namespace FinFintypeSub
variable (p p' : FinFintypeSub A)

theorem struct_aux3 : A.Struct70 (aux23 p.g p.S) := struct_map_sub _ p.word
def eq28 : Eq2 A := eqEq6 p.S p.word
def eqEqAuxAdd : Eq2 A :=
  eqEq6 (aux50 (aux23 p.g p.S)) (struct_map_sub _ p.struct_aux3) + eqEq6 (flat (aux23 p.g p.S)) (struct_pullback_sub _ p.struct_aux3)
def val : ℝ := A.fn119 p.g p.S + A.fn119 (eqInlOne p.κ₁ p.κ₂) (aux23 p.g p.S) - FinSystem.dimOf p.S * Real.log p.R - sumLogOne p.g

def rescaleBy (q : ℕ) (hq : 1 ≤ q) : FinFintypeSub A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem rescaleBy_eqEq_eq_eqEq (q : ℕ) (hq : 1 ≤ q) : (p.rescaleBy q hq).eqEqAuxAdd = p.eqEqAuxAdd := by
  have h : aux23 ((q : ℤ) • p.g) p.S = aux23 p.g p.S := aux_smul_eq_aux (by omega) _ _
  exact congrArg₂ _ (eq405 (congrArg _ h) _ _) (eq405 (congrArg _ h) _ _)

theorem rescaleBy_eq (q : ℕ) (hq : 1 ≤ q) : (p.rescaleBy q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.fn119 ((q : ℤ) • p.g) p.S + A.fn119 (eqInlOne p.κ₁ p.κ₂) (aux23 ((q : ℤ) • p.g) p.S) -
    FinSystem.dimOf p.S * Real.log (q * p.R : ℕ) - sumLogOne ((q : ℤ) • p.g) = _
  rw [smul_eq_add_dimOf_mul_log hq p.inj p.word, aux_smul_eq_aux hq', sumLog_smul_eq_sumLog hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev eqGt15 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem aux124 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.eqGt15 p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.eqGt15 p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : FinFintypeSub A where
  S := aux51 p.S p'.S
  word := struct_aux2 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.eqGt15 p').symm id
  inj := p.aux124 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem aux_add_eq_aux_eqGt_aux (h : p'.R = p.R) :
    aux23 (p.add p' h).g (p.add p' h).S = aux21 (p.eqGt15 p') (aux51 (aux23 p.g p.S) (aux23 p'.g p'.S)) :=
  (aux_submatrix_symm_eq _ _ _).trans (congrArg _ (aux_fromBlocks_zero_aux_eq_aux _ _ _ _))

theorem add_eqEq_eq_eqEq (h : p'.R = p.R) : (p.add p' h).eqEqAuxAdd = p.eqEqAuxAdd + p'.eqEqAuxAdd := by
  rw [eqEqAuxAdd, eqEqAuxAdd, eqEqAuxAdd, add_add_add_comm]
  refine congrArg₂ _ (eq405 ?_ _ _) (eq405 ?_ _ _)
  · rw [aux_add_eq_aux_eqGt_aux]; exact aux_sumSumSumComm_aux_eq _ _
  · rw [aux_add_eq_aux_eqGt_aux]; exact flat_aux_sumSumSumComm_aux _ _

theorem eqInl_eq_fromBlocks_eqInl_zero_eqInl_submatrix : eqInlOne (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (eqInlOne p.κ₁ p.κ₂) 0 0 (eqInlOne p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.eqGt15 p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [eqInlOne]
  all_goals congr 1; simp

theorem add_eq_add3 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.fn119 (p.add p' h).g (p.add p' h).S = A.fn119 p.g p.S + A.fn119 p'.g p'.S := by
    rw [← fromBlocks_zero_aux_eq _ _ p.word p'.word, ← submatrix_symm_aux_eq (.refl _) (p.eqGt15 p'), aux_refl_eq]; rfl
  have h₂ : A.fn119 (eqInlOne _ _) (aux23 (p.add p' h).g (p.add p' h).S) =
      A.fn119 (eqInlOne _ _) (aux23 p.g p.S) + A.fn119 (eqInlOne _ _) (aux23 p'.g p'.S) := by
    rw [aux_add_eq_aux_eqGt_aux, ← fromBlocks_zero_aux_eq _ _ p.struct_aux3 p'.struct_aux3, ← submatrix_symm_aux_eq (p.eqGt15 p') (.refl _), ← eqInl_eq_fromBlocks_eqInl_zero_eqInl_submatrix]; rfl
  have h₃ : FinSystem.dimOf (p.add p' h).S = FinSystem.dimOf p.S + FinSystem.dimOf p'.S := FinSystem.dimOf_oplus_sub_eq _ _
  have h₄ : sumLogOne (p.add p' h).g = sumLogOne p.g + sumLogOne p'.g :=
    (sumLog_submatrix_eq_sumLog _ _).trans (sumLog_fromBlocks_zero_eq _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end FinFintypeSub

def ExistsFinFintypeEq (a b : Eq2 A) (v : ℝ) : Prop := ∃ p : FinFintypeSub A, p.eq28 = a ∧ p.eqEqAuxAdd = b ∧ v ≤ p.val

theorem ExistsFinFintypeEq.mono {a b : Eq2 A} {v v' : ℝ} (h : ExistsFinFintypeEq a b v) (fn94 : v' ≤ v) : ExistsFinFintypeEq a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, fn94.trans h₃⟩

theorem ExistsFinFintypeEq.add {a b a' b' : Eq2 A} {v v' : ℝ} (h : ExistsFinFintypeEq a b v) (h' : ExistsFinFintypeEq a' b' v') : ExistsFinFintypeEq (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.rescaleBy p.R p.one_le).R = (p.rescaleBy p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.rescaleBy p'.R p'.one_le).add (p'.rescaleBy p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [FinFintypeSub.add_eqEq_eq_eqEq, FinFintypeSub.rescaleBy_eqEq_eq_eqEq, FinFintypeSub.rescaleBy_eqEq_eq_eqEq]
  · rw [FinFintypeSub.add_eq_add3, FinFintypeSub.rescaleBy_eq, FinFintypeSub.rescaleBy_eq]
    exact add_le_add h h'

theorem ExistsFinFintypeEq.aux23 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.Struct70 S) :
    ExistsFinFintypeEq (eqEq6 S h) (eqEq6 (aux23 g S) (struct_map_sub _ h)) (A.fn119 g S - FinSystem.dimOf S * Real.log (supEqGtOneNatAbs g) - sumLogOne g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : eqInlOne κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, eqInlOne, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (supEqGtOneNatAbs g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [FinFintypeSub.eqEqAuxAdd, eqEq_eq_zero4 (S := flat _), add_zero]
    exact eq405 ((aux_mul_eq_aux2 _ g' S).symm.trans (congrArg (GlobalSystem.aux23 · S) hp)) _ _
  · have h₁ := mul_le_aux_add (eqInlOne κ Empty) g' h
    have h₂ : Real.log (max 1 (supEqGtOneNatAbs g) : ℕ) = Real.log (supEqGtOneNatAbs g) := by
      rcases supEqGtOneNatAbs g with _ | n <;> simp
    have h₃ : sumLogOne g' = sumLogOne g := by rw [hg', sumLog_fromRows_eq_sumLog_add_sumLog]; simp [sumLogOne]
    rw [hp] at h₁
    change _ ≤ A.fn119 g' S + A.fn119 (eqInlOne κ Empty) (GlobalSystem.aux23 g' S) - FinSystem.dimOf S * Real.log (max 1 (supEqGtOneNatAbs g) : ℕ) -
      sumLogOne g'
    rw [h₂, h₃]
    linarith

theorem ExistsFinFintypeEq.zero3 {S : A.M.Sub (ι ⊕ κ)} (h : A.Struct70 S) :
    ExistsFinFintypeEq (eqEq6 S h) (eqEq6 (flat S) (struct_pullback_sub _ h) + eqEq6 (aux50 S) (struct_map_sub _ h))
      (A.fn119 (eqInlOne ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, injective_one_matrix_mulVec, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [FinFintypeSub.eqEqAuxAdd, add_comm]
    exact congrArg₂ _ (eq405 (congrArg _ (aux_one_matrix_eq S)) _ _) (eq405 (congrArg _ (aux_one_matrix_eq S)) _ _)
  · have h₁ := zero_le52 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.fn119 1 S + A.fn119 (eqInlOne ι κ) (GlobalSystem.aux23 1 S) - FinSystem.dimOf S * Real.log (1 : ℕ) - sumLogOne 1
    rw [aux_one_matrix_eq, sumLog_one_matrix_eq, Nat.cast_one, Real.log_one]
    linarith

theorem ExistsFinFintypeEq.aux37 (c : Eq2 A) : ∃ w, ExistsFinFintypeEq c c w := by
  classical
  induction c using Eq2.indic with | _ ι S h
  have h₁ := ExistsFinFintypeEq.aux23 injective_one_matrix_mulVec h
  exact ⟨_, eq405 (aux_one_matrix_eq S) _ h ▸ h₁⟩

theorem ExistsFinFintypeEq.trivObj : ExistsFinFintypeEq (0 : Eq2 A) 0 0 := by
  have h₁ := ExistsFinFintypeEq.zero3 (A := A) (ι := Empty) (κ := Empty) (S := ⊥) struct_bot_sub2
  simp only [eqEq_eq_zero4, add_zero] at h₁
  exact h₁.mono (by simpa using zero_le52 _ struct_bot_sub2)

theorem ExistsFinFintypeEq.smul_mul2 {a b : Eq2 A} {v : ℝ} (h : ExistsFinFintypeEq a b v) (n : ℕ) : ExistsFinFintypeEq (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using ExistsFinFintypeEq.trivObj
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end CoreLib.NSSmulMul
