module

public import Arithmetic.CoreLib.Counting.ProdIndicFin
public import Arithmetic.CoreLib.Counting.ExistsFintypeImpOptionBool
import Arithmetic.CoreLib.Counting.StructMulPowBoolCube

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

def ExistsOneEq {fn286 optionBoolOption boolCubeFinAdd field48 fn290 : Type} [Fintype optionBoolOption] [Fintype boolCubeFinAdd] {l : ℕ} (E : (field48 ⊕ fn290 × BoolCube l → F) → GroupRing)
    (boolCubeImpField : boolCubeFinAdd → field48 → F) (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (v : (fn286 → Term l) → GroupRing) : Prop :=
  (∀ o, ∃! s : boolCubeFinAdd × fn290, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : boolCubeFinAdd × fn290, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : optionBoolOption → Term l, indic (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (boolCubeImpField j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def elimOneEq {fn286 optionBoolOption boolCubeFinAdd field48 fn290 x2 arg46 : Type} (f3 : Option fn286 → x2 → F) (f4 : Option optionBoolOption → arg46 → F) (boolCubeImpField : boolCubeFinAdd → field48 → F)
    (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (y : boolCubeFinAdd × (field48 ⊕ fn290 × (x2 ⊕ arg46 ⊕ Unit))) : F :=
  y.2.elim (boolCubeImpField y.1) fun z => z.2.elim (f3 ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (f4 (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      indic (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def Pred54 (P : FrameDefFintype) (k σ₁ nR n2 G q₀ u : ℕ) (fn276 : Bool → ℕ) {fn286 field48 fn290 : Type} [Fintype fn286] [Fintype fn290] {l : ℕ}
    (E : (field48 ⊕ fn290 × BoolCube l → F) → GroupRing) (f : (fn286 → Term l) → GroupRing) : Prop :=
  ∃ (R optionBoolOption : Type) (_ : Fintype R) (_ : Fintype optionBoolOption) (fn225 : R → Option (ℕ × Bool)) (V : (R → F) → (fn286 → Term l) → GroupRing),
    EqSomeImpLeOne P k f fn225 V ∧ card R ≤ nR ∧ card optionBoolOption ≤ nR ∧
    ∀ (le24 : Bool) (boolCubeFinAdd x2 arg46 : Type) [Fintype boolCubeFinAdd] [Fintype x2] [Fintype arg46] (f3 : Option fn286 ↪ (x2 → F))
      (f4 : Option optionBoolOption ↪ (arg46 → F)) (N q σ : ℕ), f3 none = 0 → f4 none = 0 → fn276 le24 ≤ card boolCubeFinAdd → card boolCubeFinAdd * u ≤ N →
      q₀ + card x2 + card arg46 + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (boolCubeImpField : (R → F) → boolCubeFinAdd → field48 → F) (tg : (R → F) → boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)),
        Struct69 (N * q ^ 1020) (fun κ => elimOneEq f3 f4 (boolCubeImpField κ) (tg κ)) ∧
        (∀ κ, And3 σ₁ fn225 κ → G * #{s : boolCubeFinAdd × fn290 | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ n2) ∧
        ∀ κ, le24 = true ∨ And3 σ₁ fn225 κ → ExistsOneEq E (boolCubeImpField κ) (tg κ) (V κ)

private def elimBindGetLeft? {fn286 optionBoolOption x2 arg46 : Type} (f3 : Option fn286 → x2 → F) (f4 : Option optionBoolOption → arg46 → F)
    (o : Option (fn286 ⊕ optionBoolOption × Bool)) : x2 ⊕ arg46 ⊕ Unit → F :=
  Sum.elim (f3 (o.bind Sum.getLeft?)) (Sum.elim (f4 ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    indic ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma elimBind_none_eq_zero {fn286 optionBoolOption x2 arg46 : Type} {f3 : Option fn286 → x2 → F} {f4 : Option optionBoolOption → arg46 → F}
    (hL : f3 none = 0) (hw : f4 none = 0) : elimBindGetLeft? f3 f4 none = 0 := by
  ext (k | k | k) <;> simp [elimBindGetLeft?, hL, hw]

private lemma elimOne_boolCube_eq_gt {fn286 optionBoolOption boolCubeFinAdd field48 fn290 x2 arg46 : Type} (f3 : Option fn286 → x2 → F) (f4 : Option optionBoolOption → arg46 → F)
    (boolCubeImpField : boolCubeFinAdd → field48 → F) (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) :
    elimOneEq f3 f4 boolCubeImpField tg = fun y => y.2.elim (boolCubeImpField y.1) fun z => elimBindGetLeft? f3 f4 (tg y.1 z.1) z.2 := rfl

private lemma existsOne_prodIndic_oneElim_boolCube {l a h6 J M γ : ℕ} {𝓜 : ImpFintypeBase l} (e : ∀ k, 𝓜.fn294 k ↪ Fin (a + 1))
    {cd : 𝓜.fn298 → Fin h6 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C fn286 optionBoolOption boolCubeFinAdd : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype optionBoolOption] [Fintype boolCubeFinAdd]
    {st : X → Λ → Option (Option (fn286 ⊕ optionBoolOption × Bool))} {op : X → C → (Λ → Term l) → GroupRing} {v : (fn286 → Term l) → GroupRing}
    (h : ParMemStruct.ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (h8 : ∀ v c, op v c = 1 ∨ 𝓜.Pred7 Λ (op v c)) (h9 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h10 : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (fn94 : ∀ x, v x = ∑ y : optionBoolOption → Term l, indic (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ParMemStruct.sumImpTerm st op (Sum.elim x fun t => y t.1) v) :
    ExistsOneEq (prodIndicFin e cd J M γ) (ParMemStruct.oneElimZero (boolCubeFinAdd := boolCubeFinAdd) e cd γ st op cl) (ParMemStruct.oneBindEq γ st op) v := by
  refine ⟨fun o => ParMemStruct.oneBind_one_eq_some h (h9 o), fun t => (h10 t).imp
    (fun ht b => ParMemStruct.oneBind_one_eq_some h (ht b)) fun ht b => (ParMemStruct.boolCube_finPow_oneBind_ne h _).2 (ht b), fun x => ?_⟩
  simp only [fn94, ParMemStruct.boolCube_finPow_oneBind_ne h, ParMemStruct.prod_boolCube_prodIndic_elim e cd h hl hc h0 hγ h8]

private lemma sum_mul_one_add_actOn_true_add {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C fn286 optionBoolOption : Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype fn286] {st : X → Λ → Option (Option (fn286 ⊕ optionBoolOption))} {op : X → C → (Λ → Term l) → GroupRing}
    (hX : 2 ^ I * card X ≤ a * n) (h9 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + fn50 (ParMemStruct.ActOnDefExistsAnd st op v true)) + fn50 (ParMemStruct.ActOnDefExistsAnd st op v false)) ≤ a * (I + 2) * n + γ * card fn286 := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have x3 := Nat.mul_le_mul_left γ (ParMemStruct.abs_exists_one_eq h9)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, ParMemStruct.sum_actOn_false_eq, ParMemStruct.sum_actOn_true_eq]
  nlinarith

private lemma mul_le_mul12 {x a n Z γ c : ℕ} (hx : x ≤ a * n) (h : 16 * a * Z * n ≤ c) : 2 * (x * (5 * Z * γ)) ≤ c * γ :=
  calc 2 * (x * (5 * Z * γ)) ≤ 2 * (a * n * (8 * Z * γ)) := by gcongr; omega
    _ = 16 * a * Z * n * γ := by ring
    _ ≤ c * γ := Nat.mul_le_mul_right γ h

theorem field24 {l a a' h6 I n₀ k σ₁ J M γ : ℕ} {𝓜 : ImpFintypeBase l} {P : FrameDefFintype} (e : ∀ k, 𝓜.fn294 k ↪ Fin (a' + 1))
    {cd : 𝓜.fn298 → Fin h6 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {fn286 : Type} [Fintype fn286]
    {f : (fn286 → Term l) → GroupRing} (h : ExistsFintypeImpOptionBool 𝓜 P k σ₁ a I n₀ f) (tendstoAtTop : J = a * I + 1) (hγ : 1 ≤ γ) (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (fn276 : Bool → ℕ) (h2 : 2 * (a * (I + 2) * n₀ + γ * card fn286) ≤ fn276 false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ fn276 true * 2 ^ M) :
    Pred54 P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I) (10 ^ 5 + 4 * 2 ^ J * γ + h6 + (a' + 1) * (l + J)) (2 ^ M) fn276
      (prodIndicFin e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, optionBoolOption, iR, _, _, _, x3, st, op, fn225, V, x4, hR, x5, hX, hΛ, hC, hst, h8, x6, x7, h9,
    h10, hV⟩ := h
  refine ⟨R, optionBoolOption, iR, x3, fn225, V, x4, hR, x5, ?_⟩
  intro le24 boolCubeFinAdd x2 arg46 _ _ _ f3 f4 N q σ hL hw hcap hN hq hσ hq₀
  have p0 : 0 < 2 ^ (a * I) := by positivity
  have h11 : 2 ^ J = 2 ^ (a * I) * 2 := by rw [tendstoAtTop, pow_succ]
  have x8 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  obtain ⟨cl, hl⟩ := none_eq_zero (A := Λ) (K := Fin J) (by simp; omega)
  have h14 : γ * card X ≤ a * n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have h15 : card X ≤ a * n₀ := (Nat.le_mul_of_pos_left _ hγ).trans h14
  have x9 := Nat.mul_le_mul_right (2 ^ M * γ) hcap
  have h16 : ∀ κ, le24 = true ∨ And3 σ₁ fn225 κ → ParMemStruct.ExistsOneEqSomeVariable γ (st · · κ) (op · · κ) boolCubeFinAdd J M := fun κ hκ => by
    refine ParMemStruct.existsOne_boolCube hγ h1 (by simp; omega) (le_trans ?_ x9)
    cases le24
    · obtain ⟨g1, g2⟩ := x7 κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (sum_mul_one_add_actOn_true_add (st := (st · · κ)) (op := (op · · κ)) hG hX (h9 κ) g1
        (by convert g2))).trans h2
    · have c1 := ParMemStruct.sum_mul_one_add (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (fn276 true) _ γ ▸ mul_le_mul12 h15 h3)
  have h17 : card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases le24
    · refine Nat.le_of_mul_le_mul_left (h14.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have : a * 2 * n₀ = 2 * (a * n₀) := by ring
      omega
    · refine h15.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega : a ≤ 16 * a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => ParMemStruct.oneElimZero e cd γ (st · · κ) (op · · κ) cl, fun κ => ParMemStruct.oneBindEq γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a' + 1)] at hq hq₀
    simp only [elimOne_boolCube_eq_gt]
    exact ParMemStruct.struct_mul_pow_boolCube e cd hst h8 tendstoAtTop hΛ hC cl (elimBind_none_eq_zero hL hw) hγ h1 hN h17 (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (x7 κ hκ).2
    convert ParMemStruct.boolCube_finPow_abs_exists (h16 κ (.inr hκ)) Sum.inr
  · exact existsOne_prodIndic_oneElim_boolCube e hc h0 hγ (h16 κ hκ) hl (x6 · · κ) (h9 κ) (h10 κ) (hV κ)

end
end CoreLib.Counting
