module

public import Arithmetic.CoreLib.Counting.SumIndicGoodMul
public import Arithmetic.CoreLib.Counting.Lemmas5
public import Arithmetic.CoreLib.Counting.ExistsFintypeMulPowAdd
public import Arithmetic.CoreLib.Counting.ExistsFintypePowMulAddOfExists
public import Arithmetic.CoreLib.Counting.ExistsMidBoolCube
import Arithmetic.CoreLib.Counting.BoolCubeImpBoolCube
import Arithmetic.CoreLib.Counting.AddOneMulAddOneMulCard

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

structure EqOneAdd (𝓛 : Struct67) (V : Val) (Struct60 : Frame) (p : F670928AddEq)
    (y k₀ k₁ r h h₀ x n2 c₁ c m n3 g m₁ m₃ b w field90 : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.f670928
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : Struct60.H 0 = h
  H1 : Struct60.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : Struct60.H (r - 1) = h
  Hw : ∀ j, Struct60.H j < 2 ^ w
  ok : V.IsValid Struct60.D 0 r
  mulPowLe2 : card V.field61 * 2 ^ V.a ≤ 2 ^ b
  mulPow2 : 2 * Struct60.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  powLe : 10 ^ 8 ≤ 𝓛.T
  le3 : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev + 1) + (n2 + 1) * (card 𝓛.finAddOneFinAbbrev + 1)) * 𝓛.T ^ 5 ≤ x
  field104 : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.finBoolCubeAbbrev
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.finBoolCubeAbbrev) +
    10 ^ 4 * 2 ^ 𝓛.l * ((n2 + 𝓛.l + 𝓛.H + 2) * card 𝓛.finAddOneFinAbbrev + (𝓛.l + 2) * card 𝓛.finAbbrevEqFinBool) ≤ field90
  powMulField : (10 ^ 5 * (field90 + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + Struct60.D < 2 ^ w
  eq44 : 10 ^ 7 * (10 ^ 5 * (field90 + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.fn3 + 𝓛.T) ≤ y
  mulPowAdd2 : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.field65
  c1 : h / Struct60.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.finAbbrevEqFinBool * 2 ^ (𝓛.l + 1) + card 𝓛.finAddOneFinAbbrev * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  cardMulCardMulPow : card 𝓛.fn293 * (card 𝓛.fn290 * 2 ^ (𝓛.l + 1) + n3) * 2 ^ 𝓛.T + m₃ ≤ m₁
  addMulAddLe : (𝓛.H + 3) * (g + m₁) ≤ c
  addMulPowAddDiv : (m + p.cm) * 2 ^ 𝓛.T + h / Struct60.D + 1 ≤ m₃
  addMulAdd6 : (𝓛.H + 4) * (g + m₃) + Struct60.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.finAddOneFinAbbrev * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ Struct60.s
  mul2 : 4 * r * (2 * (Struct60.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.finAbbrevEqFinBool * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.finAddOneFinAbbrev * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ Struct60.Δ

section
open NSBoolCubeAdd
variable {𝓛 : Struct67} {V : Val} {Struct60 : Frame} {p : F670928AddEq} {y k₀ k₁ r h h₀ x n2 c₁ c m n3 g m₁ m₃ b w field90 : ℕ}
  (n : EqOneAdd 𝓛 V Struct60 p y k₀ k₁ r h h₀ x n2 c₁ c m n3 g m₁ m₃ b w field90)
include n

private lemma EqOneAdd.groupRing_field_and_eqGt (hψ : 𝓛.FinAddOneAbsEncode) (hn : 𝓛.FintypeExistsBoolCube n2)
    {MonOneAddDiv : Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 ⊕ Bool × 𝓛.finBoolCubeAbbrev → F) → GroupRing}
    (hB : ∀ j, ExistsFintypeUnitEq (p.s + card 𝓛.finBoolCubeAbbrev) p.α (MonOneAddDiv j)) :
    ∃ U : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing, @field30 Val.fn283 _ _ y U ∧ ∀ eqGt12 : GoodBoolCubeImp 𝓛 x, ∃ δ : boolCubeImpBoolCube 𝓛, ∀ xl x2,
      aux25 Struct60.H 1 (fn7 h * U (eq28 δ xl x2)) = indic (xl = x2) / 2 +
        aux25 Struct60.H r (fn7 h * eqGt12.linForm (fn129 δ) (fun j z a b => MonOneAddDiv j (fn251 z a b)) xl x2) := by
  have x3 := (existsFintype_mul_pow_add hψ hn n.cells n.powLe n.le3 n.x1 n.field104 MonOneAddDiv hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, x4⟩ := existsFintype_pow_mul_add_of_exists (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.powMulField
    (by have := n.mulPow2; omega) (existsFintype_zeroAdd_pow_mul n.ok n.mulPowLe2 n.mulPow2 x3)
  obtain ⟨U, hU, hδ⟩ := and_of_exists2 (h₀ := h₀) (y := y) hΨ n.mulPowAdd2 (by
    have h1 := n.eq44
    have h2 := n.powLe
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun eqGt12 => (hδ eqGt12).imp fun δ H xl x2 => ?_⟩
  have h0 := aux_one_single_zero (H := Struct60.H) (by rw [n.H0, n.hh]; omega)
  have h1 := x4 eqGt12 (eq28 δ xl x2)
  simp only [eq_gt_symmOne_one, eq_zero119, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, fn7, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = x2
  · simp [q]; field_simp
  · simp [q]

private lemma EqOneAdd.split {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} (hψ : 𝓛.FinAddOneAbsEncode) {U : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing} {eqGt12 : GoodBoolCubeImp 𝓛 x}
    (H : ∀ L : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing, (∀ z, SupportedBetween 0 1 (L z)) → ∑ z, nrm Struct60.D (L z) ≤ 2 ^ c₁ →
      ExistsAbsSub (2 * k₀ / 2 ^ Struct60.s) (aux25 Struct60.H 1 (∑ z, L z * U z))
        (aux25 Struct60.H (1 + k₀) (∑ z, L z * ∑ κ, indic (eqGt12.good κ) * (eqGt12.impImp κ).val E (𝓛.symmOneSymmOneDef z))))
    (δ : boolCubeImpBoolCube 𝓛) (xl x2 : 𝓛.boolCubeImpFinAdd) :
    ExistsAbsSub (2 * k₀ / 2 ^ Struct60.s) (aux25 Struct60.H 1 (fn7 h * U (eq28 δ xl x2))) (aux25 Struct60.H (1 + k₀)
      (fn7 h * eqGt12.linForm (fn129 δ) (fun _ z a b => 𝓛.fn237 (prodEqGtStructureImpSrc E) z * indic (a = b)) xl x2)) := by
  have h1 := H (fun z => indic (z = eq28 δ xl x2) * fn7 h) (fun z => (ExistsSignTypeEq.indic _).f670928.mul (supportedBetween_zero_one h)) (by
    rw [Fintype.sum_eq_single (eq28 δ xl x2) fun z hz => by simp [hz]]
    simpa using nrm_le_pow (nrm_le_pow_div Struct60.zeroLt10 h) n.c1)
  simp only [mul_assoc, sum_indic_eq_mul_eq2] at h1
  have hl := eq_zero119 δ xl x2 0
  have hr := eq_zero119 δ xl x2 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [sum_indic_good_mul eqGt12 hψ n.cells, eq_gt_symmOne_one] at h1
  change ExistsAbsSub _ _ (aux25 _ _ (_ * eqGt12.linForm _ _ (𝓛.fn230 0 _) (𝓛.fn230 1 _))) at h1
  rwa [hl, hr] at h1
end

open NSBoolCubeAdd in
theorem false4 {𝓛 : Struct67} {V : Val} {Struct60 : Frame} {p : F670928AddEq} {y k₀ k₁ r h h₀ x n2 c₁ c m n3 g m₁ m₃ b w field90 : ℕ}
    (n : EqOneAdd 𝓛 V Struct60 p y k₀ k₁ r h h₀ x n2 c₁ c m n3 g m₁ m₃ b w field90) {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} (hψ : 𝓛.FinAddOneAbsEncode)
    (hn : 𝓛.FintypeExistsBoolCube n2) (hE : ∀ z, nrm Struct60.D (E z) ≤ 2 ^ n3 ∧ SupportedBetween 0 (1 + k₀) (E z))
    (hyperfilterDefTheoremImp : ∀ f : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing, @field30 Val.fn283 _ _ y f →
      ∃ eqGt12 : GoodBoolCubeImp 𝓛 x, ∀ L : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing, (∀ z, SupportedBetween 0 1 (L z)) → ∑ z, nrm Struct60.D (L z) ≤ 2 ^ c₁ →
        ExistsAbsSub (2 * k₀ / 2 ^ Struct60.s) (aux25 Struct60.H 1 (∑ z, L z * f z))
          (aux25 Struct60.H (1 + k₀) (∑ z, L z * ∑ κ, indic (eqGt12.good κ) * (eqGt12.impImp κ).val E (𝓛.symmOneSymmOneDef z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      ExistsMidBoolCube Struct60 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid x3 hmid x4 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose MonOneAddDiv hB x5 x6 using fun j : Fin (𝓛.H + 1) =>
    (x4 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.f670928) (by omega) (by have := hj j p.f670928; omega)).aux24 𝓛.finBoolCubeAbbrev n.faces
  obtain ⟨U, hU, hδ⟩ := n.groupRing_field_and_eqGt hψ hn hB
  obtain ⟨eqGt12, x7⟩ := hyperfilterDefTheoremImp U hU
  obtain ⟨δ, hδ⟩ := hδ eqGt12
  have g1 := n.g1
  have cardMulCardMulPow := n.cardMulCardMulPow
  have addMulPowAddDiv := n.addMulPowAddDiv
  have addMulAdd6 := n.addMulAdd6
  rw [add_mul] at g1 addMulPowAddDiv
  have h6 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left addMulPowAddDiv)
  have hΓ : card 𝓛.boolCubeImpFinBoolCubeAdd ≤ 2 ^ g := card_boolCube_eq_pow_add_card_finAbbrev.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.boolCubeImpFinAdd ≤ 2 ^ g := card_boolCube_eq_pow_card_finAdd_mul.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + Struct60.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at addMulAdd6; omega
  have h8 : ∀ j z (a b : BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F), nrm Struct60.D (mid j z * indic (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    nrm_mul_le_pow (nrm_le_pow (hmid j z).1 (by omega)) (ExistsSignTypeEq.indic _)
  have h9 : ∀ j z (a b : BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F), SupportedBetween 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * indic (a = b)) :=
    fun j z a b => (hmid j z).2.mul (ExistsSignTypeEq.indic _).f670928
  have x8 := add_one_mul_add_one_mul_card eqGt12 (fn129 δ) h (r := r) (fun j => fintypeImp_struct_eq_gt_mul_indic_eq (x3 j)) (by omega) (by omega)
    (fun j z a b => (supportedBetween_zero_prodEq (fun z => (hE z).2) z).mul (ExistsSignTypeEq.indic _).f670928) h9
    (fun j z a b => nrm_mul_le_pow (nrm_le_pow (nrm_prodEq_le_pow (fun z => (hE z).1) z) (by omega)) (ExistsSignTypeEq.indic _))
    (fun j z a b => nrm_le_pow (h8 j z a b) (by omega)) (by omega) hΓ hS n.addMulAddLe
  have pure := existsAbs_one_div_pow_aux_mul_linForm eqGt12 (fn129 δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (h9 j z a b).mono le_rfl (by have := hj j k₁; omega)) h8 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have h10 := add_one_mul_add_one_mul_card eqGt12 (fn129 δ) h (r := r) (fun j => x6 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (h9 j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (x5 j _).2) h8
    (fun j z a b => nrm_le_pow (x5 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at h10
  obtain ⟨A, hA, ha, hc⟩ := rank_le_add_and (r := r) (fun xl x2 => hδ xl x2 ▸ n.split hψ x7 δ xl x2) x8 pure h10
    (by omega)
  refine false12 (R := 4 * r * (2 * (Struct60.D * h) + 1) ^ r * card 𝓛.boolCubeImpFinBoolCubeAdd) card_boolCube_eq_pow_card_finAdd_mul A (hA.trans ?_) ha hc n.acc
    (card_boolCube_eq_pow_add_card_finAbbrev (𝓛 := 𝓛) ▸ n.mul2)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.f670928 : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end CoreLib.Counting
