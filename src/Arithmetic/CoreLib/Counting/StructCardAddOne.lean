module

public import Arithmetic.CoreLib.Counting.InlTrueEq

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J finAbbrevEq L : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : finAbbrevEq ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def addOneMulPowAdd (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev finAddOne (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma mul_pow_addOne_eq {κ : Type} (ρ : J × (Bool ⊕ finAbbrevEq) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (fn94 : ∀ j, Unary (v · j)) (hu : Unary u) (ψ : finAddOne D → F) : fn163 (8 * 2 ^ addOneMulPowAdd D) fun z => indic (z o =
      ψ ((EqEqInvFalse g (InlTrueEq2 fun p => z (ρ p)) D y, fun s => v z ((eqEq9 g D s)⁻¹ y)), InlTrueEq2 (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, Unary f → ExistsFinsetLe 1 f := fun ⟨i, φ, h⟩ => funext h ▸ ExistsFinsetLe.one_one i φ
  have t : ∀ j, ExistsFinsetLe 2 fun z : κ → F => InlTrueEq2 (fun p => z (ρ p)) j := fun j => (ExistsFinsetLe.aux45 _).one_one2 (.aux45 _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (existsFinset_mul_pow_eq g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have eqEq21 := existsFinset_card_mul_eq fun s => (f s ((eqEq9 g D s)⁻¹ y)).one_one2 (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (eqEq21.one_one2 (existsFinset_card_mul_eq fun s => l (fn94 ((eqEq9 g D s)⁻¹ y))) Prod.mk).one_one2
    ((t y).one_one2 ((l (fn94 y)).one_one2 (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact mul_pow2 (((ExistsFinsetLe.aux45 o).one_one2 view fun a b => indic (a = b)).mono (by simp [addOneMulPowAdd]; omega))

def finAddOne.Pred50 {D : ℕ} (b : Bool) (p : finAddOne D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def finAddOne.mul10 {D : ℕ} (b : Bool) (p : finAddOne D) : F := cond b (indic (p.2.1 true) * p.2.2.1) (selMat p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ finAbbrevEq) → ι) (ρ' : J × L → ι)

lemma struct_card_bool_mul_pow_addOne_imp : Struct69 (card (Bool × J) * (8 * 2 ^ addOneMulPowAdd D))
    fun (z : ι → F) (p : Bool × J) => indic (Pred50 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.fn283
  exact aux524 (card_mul_eq_gt fun p : Bool × J => mul_pow_addOne_eq g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => indic (u.Pred50 p.1)) fun z => indic_eq_indic funext_iff

lemma struct_card_bool_mul (hk : card J < 2 ^ n) (r : Bool × J → ι) : Struct69 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => invFunEncodeLemma_prj n (fn82 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.fn283
  refine aux524 (card_mul_eq_gt fun b => card_add_one_mul (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .aux45 _) fun _ _ => .aux45 _) fun z => indic_eq_indic ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact encode_invFun_eq_prj ((card_le_univ _).trans_lt hk),
    fun h => congrFun (eq_invFun h)⟩

def fn206 (c : J × (Bool ⊕ finAbbrevEq) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : fn286 (t + 1) L → F :=
  Sum.elim (fn145 g D e₄ e₅ c ν j) fun p => mul10 g D c (fun y => z (y, p.2)) p.1 j

lemma struct_card_add_one (r : Bool → J → Fin n → ι) : Struct69 (card (J × fn286 (t + 1) L) * (8 * 2 ^ addOneMulPowAdd D))
    fun (z : ι → F) (p : J × fn286 (t + 1) L) =>
      fn206 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.fn283
  let κ := ι ⊕ J × fn286 (t + 1) L
  refine aux524 (card_mul_eq_gt ?_) fun z => indic_eq_indic funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact mul_pow_addOne_eq g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => indic (u.2.1 true ∨ u.Pred50 true)
  · refine i.cases (mul_pow_addOne_eq g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => indic (u.Pred50 b)) fun j => ?_
    exact mul_pow_addOne_eq g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => eq_gt_extend_eq_unary e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (eq_gt_extend_eq_unary e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.Pred50 b then u.2.2.2 else u.mul10 b
  · exact mul_pow_addOne_eq g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .aux45 (.inl (ρ' (y, i.2)))) (.const 0)
      (finAddOne.mul10 i.1)

lemma card_mul [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × fn286 (t + 1) L → F) → GroupRing} (h : fn163 s Φ) :
    fn163 (card J * (50 * 2 ^ addOneMulPowAdd D * (n + card (fn286 (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      fn206 g D e₄ e₅ (fun p => z (ρ p)) (invFunPredVariable g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (struct_card_bool_mul_pow_addOne_imp g D ρ).use ((struct_card_bool_mul hk Sum.inr).use
    ((struct_card_add_one g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (eq_gt_eq_gt11 h (Sum.map (fun i => .inl (.inl i)) id))))
  refine aux523 (aux524 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, indic_eq_one_iff]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have field51 : 1 ≤ 2 ^ addOneMulPowAdd D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ addOneMulPowAdd D = a, card (fn286 (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le field51
    ring_nf
    omega

end
end CoreLib.Counting.HeightTransfer
