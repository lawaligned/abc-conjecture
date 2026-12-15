module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp

@[expose] public section

namespace CoreLib.Counting.NSAux.NSEqZeroOr
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev bool2 := Bool ⊕ Unit → F

def eqEq10 (b : bool2) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : bool2) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def ImpValidAnd (act : Prop) (b : bool2) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_eq_zero_add {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma sum_eq_sum_elim {K : Type} [AddCommMonoid K] (f : bool2 → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → GroupRing) (act : Prop)
def actElimInl (s : Tri) : GroupRing :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else indic (s = none)
def mul8 (b : bool2) : GroupRing := indic (ImpValidAnd act b) * if act then ψ (eqEq10 b) else 1

variable {ψ act}
lemma struct_act_imp_actElim {D i : ℕ} {p : AbbrevTriEq} {I : Prop}
    (h : Struct6 D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    Struct6 D i p (act → I) (actElimInl ψ act) := by
  unfold actElimInl
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using Struct6.aux32 p

lemma actElim_act_eq_sum (s : Tri) :
    actElimInl ψ act s = ∑ b : bool2, indic (∀ c, b (.inl c) = indic (s = some c)) * mul8 ψ act b := by
  rw [sum_eq_sum_elim]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_eq_zero_add, actElimInl, mul8, ImpValidAnd, valid, eqEq10, ha, funext_iff]

lemma mul_act_eq_zero {b : bool2} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : mul8 ψ act b = 0 := by
  have : ¬ ImpValidAnd act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [mul8, this]

lemma inl_false_eq_one {b : bool2} (h : (eqEq10 b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold eqEq10 at h; split_ifs at h <;> simp_all

end
end CoreLib.Counting.NSAux.NSEqZeroOr
