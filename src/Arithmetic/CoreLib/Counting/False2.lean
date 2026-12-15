module

public import Arithmetic.CoreLib.Counting.StructFlatOneAdd

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open NSAux

theorem false9 (h₁ : ZeroLtImpExistsOne) (h₂ : ExistsGeExists) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := heightFn h₁ h₂
  obtain ⟨cp, hp⟩ := eq_indic_inr_eq_of_exists_zero
  obtain ⟨e', x2, par⟩ := struct_field ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, x3, x4, falseTrueDef, xC, W⟩ := fn178 e'
  have h6 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) x2).trans x3
  obtain ⟨C₁, fn55⟩ := fn134 c2 h6 falseTrueDef xC x4 W
  obtain ⟨C₂, X⟩ := valStruct (c2.trans ((Nat.le_self_pow (by omega) c).trans h6)) fn55
  obtain ⟨C₃, Y⟩ := valStruct2 (by omega) c2 x3 falseTrueDef xC x4 W fn55
  obtain ⟨n₁, β, K', K0, q⟩ := absLe_of_exists_zero h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.field104 h.mulAddC₀'PowLe
  obtain ⟨ε⟩ := nonempty_boolCube_equiv_add P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.field70 h.l1 P.H.succ_pos h.addOneLePow2 h.le10 h.field51
    (le_trans (by omega) h.addOneMulAddField) h.mulLogAddOneMul h.fieldLeAddOneMul
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.field99 × Bool ⊕ Fin P.field65)
    (β := BoolCube P.T) (by simpa [add_assoc] using h.addOneMulAddField)
  have c0 : card Val.fn283.field61 = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@finImpSignType Val.fn283) = 6561 := by rw [card_finImp_eq_add, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, x5, v6, x6⟩ := L Val.fn283 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.field92 P.no (a * P.I₁ + 1) P.γ₁ P.field145
    Val.isValid3 h.oneLe10 h.zeroAddLePow h.oneLe h.mulLeField h.mulAddFieldPowLe h.dvdPowAddOne h.mulLePowAddOne h.mulAddFieldMulLe h.oneLe9 h.lePow4 le_rfl (cf ▸ h.addMulLtPow)
  have arg53 : card (P.finPowDefEq ⟨a, e, K, n₀, cp⟩ ε ψ cn).fn3 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.field65) := by simp
  refine false4 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.addC₀'AddMulLe)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(nrm_le_nrm3 h.zeroLt4 h.D1 _).trans (x5 z).1, (x5 z).2⟩) (fun f hf => ?_)
    fun j => eq5 h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.powMulAddOneMul (cf ▸ h.addMulAddLe2) h.zeroAddLe h.addOneLe) ε ψ cn j
  exact existsAbs_mul_div_pow (𝓛 := P.finPowDefEq ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.Struct60 _, P.field88, 1, 1, P.c₁, P.σ₁⟩)
    (x6 P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.fn293))) h.oneLe2
      (arg53 ▸ h.powAddOneMulAdd) rfl h.zeroAddPowMulPow h.powMulLe2 h.D1 rfl (struct_flat_one_add h) h.addOneMulPowMul h.mulPowFieldAddOneStruct (arg53 ▸ h.mulAddMulAddMul)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.mulPowLe2 h.mulPow2 (by positivity) h.cardFinPowLePow h.addOneLePow2 h.powLe h.le10
    h.addMulAddFieldAdd h.fieldLePow

end
end CoreLib.Counting
