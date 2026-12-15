module

public import Arithmetic.CoreLib.Counting.Lemmas8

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

lemma nonempty_boolCube_equiv_add (m l : ℕ) : Nonempty (BoolCube m × BoolCube l ≃+ BoolCube (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (BoolCube m × BoolCube l) (BoolCube (m + l)) (by simp)).toAddEquiv⟩

variable {k : Zero5} {field103 : StructureLamC₀'} {P : Lam}
lemma struct_flat_one_add (h : Struct39 k field103 P) : (P.Struct60 k).Flat 1 (1 + k.e * P.I₁) P.field88 :=
  ⟨le_rfl, by simpa [Lam.Struct60] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [Lam.Struct60]; rw [if_neg (by omega), if_pos b']⟩
lemma struct_flat_addOne_field (h : Struct39 k field103 P) : (P.Struct60 k).Flat (P.i₁ k) (P.addOneMulDefStruct k) P.field81 := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold Lam.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [Lam.Struct60]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold Lam.i₁; omega
    simp only [Lam.Struct60]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma struct_flat_addOne_add (r) : (P.Struct60 k).Flat (P.addOneMulDefStruct k + 1) r P.h := by
  have : P.i₁ k ≤ P.addOneMulDefStruct k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [Lam.Struct60] <;> split_ifs <;> omega

lemma box_eqEq_field_struct (h : Struct39 k field103 P) (X : ValStructFrameStructImp field103.x field103.C field103.C₂) (Y : ValStructFrame field103.e' field103.x field103.C field103.C₃) (hK : 0 < field103.K) {φ}
    (hφ : AbsLeAddMulAnd (field103.x + 1) field103.K P.C₀ P.C₀' field103.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.fn293 * card (P.finPowMulAdd k) + (P.π + (P.field70 + (P.field99 * 2 + P.field65)))) (h2 : card J₂ ≤ P.W₀ + P.field54)
    (h3 : card Kv ≤ P.powMulAddPowAdd k) (i) (hi : P.addOneMulDefStruct k + 1 ≤ i) (hr : i + (P.addAdd k field103).f670928 ≤ P.r k field103) :
    @Box _ _ (P.eqEqAddOneAdd k field103 φ) (P.Struct60 k) P.h i (P.addAdd k field103) _ (both
      (eqGtEqBoolCube (T := P.T) (J := J₁) (finAbbrevEq := Fin P.T ⊕ Fin P.T) (Kv := BoolCube (P.l + 1)))
      (both (eqGtEqBoolCube (J := J₂) (finAbbrevEq := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (prodDeductionEq (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.field13))) (finAbbrevEq := Fin (P.field13 - 2)) (Kv := Fin 2)))) := by
  let _ := P.eqEqAddOneAdd k field103 φ
  have env : FlatAndLe (P.eqEqAddOneAdd k field103 φ) (P.Struct60 k) field103.x field103.C P.T P.h (P.addOneMulDefStruct k + 1) (P.r k field103) P.v₀ field103.K P.n :=
    ⟨struct_flat_addOne_add _, h.leMulPow, h.powLe, h.zeroLt5, h.le11, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.eqEq_struct a b).mono Val.aux515, h.mulLeMulPow, h.mulPowLe, h.mulPowMulAddMul2, h.addC₀'AddMulLe⟩
  have e : (P.addAdd k field103).f670928 = 3 * P.Def2 + 0 + (3 * P.Def2 + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J finAbbrevEq Kv : Type} (x : BoolCube P.T → J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F), ExistsSignTypeEq (eqGtEqBoolCube x) :=
    fun x => ExistsSignTypeEq.indic _
  have sc : ∀ x, ExistsSignTypeEq (prodDeductionEq (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.field13))) (finAbbrevEq := Fin (P.field13 - 2))
    (Kv := Fin 2) x) := fun x => ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.indic _
  have mulPowLe2 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.Def2 hi (by omega) rfl h.addPowLePowAdd h.cardMulCardFinPowAdd h.powMulDivAddMul h.mulLe4 h.mulLePow
    J₁ (Fin P.T ⊕ Fin P.T) (BoolCube (P.l + 1)) h1 (by simp) (by simp)
  have mulPow2 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.Def2 + 0)) _ (P.T + P.T) _ P.v P.Def2 (by omega) (by omega) rfl h.addPowLePowMul h.addFieldMulPowMulLe
    h.powMulDivAddMul2 h.mulLe4 h.mulLePow J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have cardFinPowLePow := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.Def2 + 0) + (3 * P.Def2 + 0)) P.W₃ P.field13 P.kt P.z P.lam P.v (by omega)
    (by omega) h.fieldLe h.fieldPowLePow h.le23 h.logAddPowLeLam h.mulAddLogAddPow h.mulPowMulFieldMul h.powDivAddMulField h.mulLe3 h.powMulLamMulLe (Fin P.W₃) (Fin (2 ^ (2 * P.field13)))
    (Fin (P.field13 - 2)) (Fin 2) (by simp) (by simp) (by have := h.leField; simp; omega)
  exact mulPowLe2.both (mulPow2.both cardFinPowLePow (sp (ι := Unit)) sc ((struct_flat_addOne_add (P.r k field103)).aux36 (by omega) (by omega) (by
    change _ + (3 * P.Def2 + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((struct_flat_addOne_add (P.r k field103)).aux36 hi (by omega) hr)

lemma eq5 (h : Struct39 k field103 P) (L : ImpImp6 k.a k.e k.K k.n₀) (X : ValStructFrameStructImp field103.x field103.C field103.C₂) (Y : ValStructFrame field103.e' field103.x field103.C field103.C₃)
    (hK : 0 < field103.K) {φ} (hφ : AbsLeAddMulAnd (field103.x + 1) field103.K P.C₀ P.C₀' field103.β P.n φ) {V₁ : Val} {E : (P.boolCubeAddOne k → F) → GroupRing}
    (v1 : V₁.IsValid P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.field61 ≤ 2 * (k.e * P.I₁))
    (hE : @fn163 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @ExistsMidBoolCube (P.eqEqAddOneAdd k field103 φ) (P.Struct60 k) (P.finPowDefEq k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.addOneMulDefStruct k + 1) (P.r k field103) (P.p k field103) := by
  obtain ⟨ε₂⟩ := nonempty_boolCube_equiv_add P.T₂ P.l₂
  have h6 : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.addOneMulDefStruct k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold Lam.addOneMulDefStruct; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, powMulField, mul_le_add5, -, x2⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.field46 P.field83 P.field85
    (k.a * P.I₂ + 1) P.γ₂ P.field95 (v1.mono le_rfl le_rfl (by omega)) h.oneLe7 (v2 ▸ h.addLePow) h.oneLeField2 h.mulFieldLeField h.mulFieldAddFieldPow h.fieldDvdPow h.mulFieldLePow h.mulFieldAddFieldMul h.oneLe4
    h.lePow6 le_rfl (lt_of_le_of_lt (by rw [card_finImp_eq_add, v2]; gcongr) h.addMulPowAddMul)
  have s1 := x2 P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.boolCubeAddOne k) ⟨P.Struct60 k, P.field81, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.fn276 h.oneLe8 h.cardBoolCubeLe (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.addPowMulPowMul) h.powMulLe h.D1 rfl ((struct_flat_addOne_field h).aux36 (by omega) (by omega) (by omega))
    h.addMulPowMulPowMul h.mulPowFieldStructFieldMul h.mulAddMulAddMul2 h.mulPowMulLeField _ (@MonoBoolCubeImp.loc V₁ (@fn186 V₁) _ _ _ _ hE)
  clear x2
  revert E'
  rw [v2]
  intro E' powMulField mul_le_add5 s1
  let _ := P.eqEqAddOneAdd k field103 φ
  have h8 : card (BoolCube (P.T₂ + P.l₂) × P.boolCubeAddOne k) = P.powAddMul k := by simp [Lam.powAddMul]
  have s2 := existsFintype_eq_gt_mul (X := BoolCube (P.T₂ + P.l₂) × P.boolCubeAddOne k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (h8 ▸ h.mulPowMulAddOne2) h.powMulLtPow h.lePow2
  have h9 := struct_zero_pow_mul_card_mul_false (T := P.T) (Q := Fin P.W₀) s2 powMulField h.powLe (by simp) h.mulLeMulFieldMul (by simpa using h.addFieldAddOneMul) h.lePow
    (by simpa [Lam.powMulDefMulAddEq] using h.mulPowMulLePow)
  have h10 : card (Fin P.W₀ × Fin (P.fn276 false) ⊕ Fin P.field54 × Fin (P.fn276 true)) = P.mulAddMulDefCardMul := by simp [Lam.mulAddMulDefCardMul, Lam.fn276]
  have h11 := mul_mul_add2 (Struct60 := P.Struct60 k) (T := P.T) (W := P.W₃) (k := P.field13)
    (J := Fin P.W₀ × Fin (P.fn276 false) ⊕ Fin P.field54 × Fin (P.fn276 true))
    (c := P.c + (P.cardMulCard k + (P.p₂ k).S) * 2 ^ P.T) mul_le_add5 h.zeroLt4 h.d1 h.d2
    (fun i hi => (Val.eqEq_struct i.zero_le (by omega)).mono Val.aux516)
    (le_trans (by gcongr; omega) h.d3) (h10 ▸ h.mulMulAddLeMulPow) ((struct_flat_addOne_field h).aux36 (by omega) (by omega) (by omega)) (h10 ▸ h.addCardMulAddMulPow)
  rw [h8, Fintype.card_fin] at h9
  rw [h10] at h11
  have h14 : fn153 (P.Struct60 k) (P.i₁ k + j * P.k₁ k) (P.c + P.cardMulCard k * 2 ^ P.T) (P.p₂ k + P.p₃) (prodEqGtStructureImpSrc (J := P.fn293) E) _ :=
    ((fn153.ofData (existsFintype_zero_prodEq_eq E)).trans ((((h9.mono (q := P.p₂ k) h.addCardMulMulPowLe rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((h11.both fun _ => ExistsSignTypeEq.indic _).mono (q := P.p₃) (by simp [Lam.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have f3 : fn153 (P.Struct60 k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.finPowDefEq k ε ψ cn).fn237 (prodEqGtStructureImpSrc E)) _ :=
    (fn153.ofData (existsFintype_card_mul_card_mul_pow_add (P.finPowDefEq k ε ψ cn) _)).trans (h14.both fun _ => ExistsSignTypeEq.indic _)
  have h15 : (P.pre k).f670928 = P.k₁ k := Nat.zero_add _
  have := existsMid_struct_f670928_add (h := P.h) (i₂ := P.addOneMulDefStruct k + 1) (r := P.r k field103) f3 (fun x => (ExistsSignTypeEq.indic _).mul ((ExistsSignTypeEq.indic _).mul
    (ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.indic _))) (by omega) fun i a b =>
    box_eqEq_field_struct h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, h8]; rfl) i a b
  rwa [h15] at this

end
end CoreLib.Counting
