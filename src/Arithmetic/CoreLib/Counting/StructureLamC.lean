module

public import Arithmetic.CoreLib.Counting.CardFinImpEqAdd
public import Arithmetic.CoreLib.Counting.OneEncodeSubPowTheorem
public import Arithmetic.CoreLib.Counting.False
public import Arithmetic.CoreLib.Counting.ValStructFrame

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

structure Zero5 where
  (a e K n₀ cp : ℕ)
structure StructureLamC₀' where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure Lam where
  (T' l H π b q field70 field99 field65 k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co field92 no γ₁ field145 σ₁ q₁ I₂ field46 field83 field85 γ₂ field95 σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ field88 field81 field110 field89 Λ field54 x₂ d field13 W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n field112 c₁ c c₂ g m₁ m₃ field171 w field90 : ℕ)
  zeroLt10 : 0 < D

namespace Lam
variable (k : Zero5) (field103 : StructureLamC₀') (P : Lam)
abbrev T := P.T' + (P.l + 1)
abbrev fn293 := Fin P.W₀ × BoolCube (P.T₂ + P.l₂)
abbrev predMulAddOneMul := Pred67 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.field145 (P.l + 1) (0 + k.a + 1)
abbrev finPowMulAdd := finPowOne (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev boolCubeAddOne := P.predMulAddOneMul k ⊕ P.finPowMulAdd k × BoolCube (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev predMulAdd := Pred67 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.field95 P.l₂ (P.α k + k.a + 1) ⊕
  finPowOne (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × BoolCube P.l₂
abbrev finPowDefEq (ε : BoolCube P.T' × BoolCube (P.l + 1) ≃+ BoolCube P.T)
    (ψ : (BoolCube P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → BoolCube P.T × Fin (P.H + 1) × Fin P.π →
      BoolCube P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.field70))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.field99 × Bool ⊕ Fin P.field65 ↪ BoolCube P.T) : Struct67 :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.field70, P.field99, P.field65, P.k₀, ε, P.fn293, P.predMulAddOneMul k, P.finPowMulAdd k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def addOneMulDefStruct := P.i₁ k + (P.H + 1) * P.k₁ k
def Struct60 : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.field88 else if j < P.addOneMulDefStruct k then P.field81 else P.h,
  P.D, P.s, P.Δ, P.zeroLt10⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * dimOf (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def mulAddMul := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * dimOf (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def powMulDefMulAddEq := 2 ^ (k.a * P.I₂) * P.n₂ k
def mulAddMulPowMul := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * dimOf (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.field95 + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def fn276 (b : Bool) := cond b P.field89 P.field110
def powAddMul := 2 ^ (P.T₂ + P.l₂) * card (P.boolCubeAddOne k)
def fn65 (b : Bool) := 2 * P.fn276 b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.powMulDefMulAddEq k +
  10 ^ 6 * (P.fn276 b * card (P.predMulAdd k) + P.powAddMul k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def mulAddMulDefCardMul := P.W₀ * P.field110 + P.field54 * P.field89
def cardMulCard := card P.fn293 * card (P.finPowMulAdd k) * 2 ^ (P.l + 1)
def p₁ : F670928AddEq := ⟨0, 0, P.cardMulCard k, 0, P.cardMulCard k⟩
def p₂ : F670928AddEq := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.fn65 k false + P.field110 * card (P.predMulAdd k) + P.powMulDefMulAddEq k + (k.e * P.I₂ + 1) * P.T) +
    P.field54 * (P.fn65 k true + P.field89 * card (P.predMulAdd k) + P.powMulDefMulAddEq k + P.powAddMul k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.powMulDefMulAddEq k + P.field110 * card (P.predMulAdd k) + 3 * P.T) +
    P.field54 * (P.powMulDefMulAddEq k + P.powAddMul k + P.field89 * card (P.predMulAdd k) + 3 * P.T)⟩
def p₃ : F670928AddEq := ⟨1, P.mulAddMulDefCardMul * P.field13, 10 * (P.mulAddMulDefCardMul * P.field13 + 1), 0, P.mulAddMulDefCardMul * P.field13 + 1⟩
def pre : F670928AddEq := P.p₁ k + (P.p₂ k + P.p₃)
def Def2 := Nat.log 2 P.T + 1
def mul8 (u : ℕ) : F670928AddEq := mulDimOfMul field103.C₂ field103.K P.Def2 P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def powMulAddPowAdd := P.powMulDefMulAddEq k + P.powAddMul k
def fn222 : F670928AddEq := ⟨P.lam, P.z ^ 2 * P.lam * field103.K * P.v, P.z ^ 2 * P.lam * field103.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def addAdd : F670928AddEq := P.mul8 field103 (2 ^ (P.l + 1)) + (P.mul8 field103 (P.powMulAddPowAdd k) + P.fn222 field103)
def p : F670928AddEq := P.addAdd k field103 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.addOneMulDefStruct k + 1 + (P.H + 1) * (P.p k field103).f670928
abbrev eqEqAddOneAdd (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.eqEq13 (P.addOneMulDefStruct k + 1) ((P.H + 1) * (P.p k field103).f670928) φ).aux16 (Val.eqEq13 0 (P.addOneMulDefStruct k + 1) (oneEncodeSubPowTheorem P.d))
end Lam

structure Struct39 (k : Zero5) (field103 : StructureLamC₀') (P : Lam) : Prop where
  oneLe10 : 1 ≤ P.I₁
  zeroAddLePow : 0 + 3 ≤ 2 ^ P.I₁
  oneLe : 1 ≤ P.Co
  mulLeField : k.K * P.Co ≤ P.field92
  mulAddFieldPowLe : k.n₀ * (P.Co + P.field92) ^ 3 ≤ P.no
  dvdPowAddOne : P.no ∣ 2 ^ (P.l + 1)
  mulLePowAddOne : k.K * P.no ≤ 2 ^ (P.l + 1)
  mulAddFieldMulLe : k.K * (P.Co + P.field92) * P.no ≤ P.D₁
  oneLe9 : 1 ≤ P.γ₁
  lePow4 : P.γ₁ ≤ 2 ^ P.I₁
  addMulLtPow : 6561 + k.a * P.I₁ < 2 ^ P.field145
  powMulAddOneMul : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  addMulAddLe2 : 6561 + k.a * P.I₁ + P.field145 ≤ P.q₁
  zeroAddLe : 0 + k.a + 1000 ≤ P.q₁
  addOneLe : P.l + 1 ≤ P.q₁
  powAddOneMulAdd : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.field65) ≤ P.y
  zeroAddPowMulPow : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  powMulLe2 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  addOneMulPowMul : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * dimOf (2 ^ (P.l + 1))) + 3) + P.s ≤ P.field88
  mulPowFieldAddOneStruct : (mulPowDiv k.K P.Co P.field92 (P.l + 1)).Struct11 P.field88 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  mulAddMulAddMul : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.field65) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.fn293) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  oneLe2 : 1 ≤ P.y
  zeroLt4 : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.field88
  HH : P.field88 ≤ P.field81
  l1 : 0 < P.q
  field51 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  addOneMulAddField : (P.H + 1) * P.π + P.field99 * 2 + P.field65 ≤ 2 ^ P.T
  mulLogAddOneMul : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.field70
  fieldLeAddOneMul : P.field70 ≤ (P.H + 1) * P.π
  addOneLePow2 : P.H + 1 ≤ 2 ^ P.b
  le10 : P.b ≤ P.T
  powLe : 10 ^ 8 ≤ P.T
  mulPowLe2 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  mulPow2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.field99 * 2 ^ P.T)
  cardFinPowLePow : card (P.finPowMulAdd k) ≤ 2 ^ P.T
  addMulAddFieldAdd : (P.k₀ + k.e * P.I₁ + P.field99 + P.field65 + (P.H + 1) * (P.π + card P.fn293 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.predMulAddOneMul k) + card (P.finPowMulAdd k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.field145 +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.field112
  fieldLePow : P.field112 ≤ 2 ^ P.T
  oneLe7 : 1 ≤ P.I₂
  addLePow : P.α k + 3 ≤ 2 ^ P.I₂
  oneLeField2 : 1 ≤ P.field46
  mulFieldLeField : k.K * P.field46 ≤ P.field83
  mulFieldAddFieldPow : k.n₀ * (P.field46 + P.field83) ^ 3 ≤ P.field85
  fieldDvdPow : P.field85 ∣ 2 ^ P.l₂
  mulFieldLePow : k.K * P.field85 ≤ 2 ^ P.l₂
  mulFieldAddFieldMul : k.K * (P.field46 + P.field83) * P.field85 ≤ P.D₁
  oneLe4 : 1 ≤ P.γ₂
  lePow6 : P.γ₂ ≤ 2 ^ P.I₂
  addMulPowAddMul : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.field95
  oneLe8 : 1 ≤ P.y₂ k
  cardBoolCubeLe : card (P.boolCubeAddOne k) ≤ P.y₂ k
  addPowMulPowMul : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  powMulLe : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  addMulPowMulPowMul : P.c₂ + P.W₀ * 2 ^ P.T * P.powMulDefMulAddEq k * (4 * (k.K * 2 ^ P.l₂ * dimOf (2 ^ P.l₂)) + 3) + P.s ≤ P.field81
  mulPowFieldStructFieldMul : (mulPowDiv k.K P.field46 P.field83 P.l₂).Struct11 P.field81 (P.W₀ * 2 ^ P.T * P.powMulDefMulAddEq k) P.σ₂
  mulAddMulAddMul2 : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.boolCubeAddOne k) * 2 ^ P.T₂)) ≤ P.field110 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  mulPowMulLeField : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.field89 * 2 ^ (k.a * P.I₂ + 1)
  mulPowMulAddOne2 : ∀ b, 2 * (P.fn276 b * (2 ^ (k.a * P.I₂ + 1) + card (P.predMulAdd k)) + P.powAddMul k + 1) ≤ 2 ^ P.Λ
  powMulLtPow : P.powMulDefMulAddEq k < 2 ^ P.Λ
  lePow2 : P.q₂ k ≤ 2 ^ P.Λ
  mulLeMulFieldMul : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.field54 * 2 ^ P.T)
  addFieldAddOneMul : (P.W₀ + P.field54 + 1) * P.T ^ 5 ≤ P.x₂
  lePow : P.x₂ ≤ 2 ^ P.T
  mulPowMulLePow : P.W₀ * P.powMulDefMulAddEq k ≤ 2 ^ P.T
  addCardMulMulPowLe : P.c + P.cardMulCard k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.mulAddMulPowMul k + P.mulAddMulPowMul k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.predMulAdd k) + (P.addOneMulDefStruct k + 1) * (P.d + 1) + 3 ≤ P.field13
  mulMulAddLeMulPow : 2 * P.mulAddMulDefCardMul ≤ P.W₃ * 2 ^ (2 * P.field13)
  addCardMulAddMulPow : P.c + (P.cardMulCard k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.mulAddMulDefCardMul * P.field13 + 1) * 2 ^ P.T + P.s ≤ P.field81
  x1 : 1 ≤ P.C₀
  field104 : 32 * (field103.x + 1 + 1) * (P.C₀ + field103.β) ≤ P.C₀'
  mulAddC₀'PowLe : field103.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  leMulPow : P.Δ ≤ P.v₀ * 2 ^ P.T
  zeroLt5 : 0 < P.n
  le11 : P.n ≤ P.T
  mulLeMulPow : 256 * field103.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  mulPowLe : 512 * field103.C ^ 2 ≤ P.C₀
  mulPowMulAddMul2 : 256 * field103.C ^ 2 * (field103.x + 2) * (P.C₀ + field103.β) ≤ P.C₀'
  addC₀'AddMulLe : (P.C₀ + P.C₀' + field103.β) * P.n ≤ P.D
  addPowLePowAdd : (P.T + P.T + P.T) ^ field103.C₂ ≤ 2 ^ (P.l + 1)
  cardMulCardFinPowAdd : (card P.fn293 * card (P.finPowMulAdd k) + (P.π + (P.field70 + (P.field99 * 2 + P.field65)))) * 2 ^ (P.l + 1) ≤ P.v
  powMulDivAddMul : 2 ^ (3 * P.T / 4 + field103.C₂) * 2 ^ (P.l + 1) ≤ P.v
  mulLe4 : field103.C₂ * P.v₀ ≤ P.v
  mulLePow : field103.C₂ * P.v ≤ 2 ^ P.T
  addPowLePowMul : (P.T + P.T + P.T) ^ field103.C₂ ≤ P.powMulAddPowAdd k
  addFieldMulPowMulLe : (P.W₀ + P.field54) * P.powMulAddPowAdd k ≤ P.v
  powMulDivAddMul2 : 2 ^ (3 * P.T / 4 + field103.C₂) * P.powMulAddPowAdd k ≤ P.v
  fieldLe : P.field13 ≤ P.T
  fieldPowLePow : P.field13 ^ 2 ≤ P.z ^ field103.e'
  le23 : field103.C₃ ≤ P.z
  logAddPowLeLam : (Nat.log 2 P.T + 2) ^ field103.C₃ ≤ P.lam
  mulAddLogAddPow : field103.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  mulPowMulFieldMul : P.W₃ * 2 ^ (2 * P.field13) * (P.field13 + 1) ≤ P.v
  powDivAddMulField : 2 ^ (P.T / 2 + 2 * P.field13 + P.kt) * P.T ^ field103.C₃ ≤ P.v
  mulLe3 : field103.C₃ * P.v₀ ≤ P.v
  powMulLamMulLe : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  leField : 2 ≤ P.field13
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → EqOneAdd (P.finPowDefEq k ε ψ cn) (P.eqEqAddOneAdd k field103 φ) (P.Struct60 k) (P.p k field103) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k field103) P.h P.h₀ P.field112 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.mulAddMul k) P.g P.m₁ P.m₃
    P.field171 P.w P.field90

end
end CoreLib.Counting
