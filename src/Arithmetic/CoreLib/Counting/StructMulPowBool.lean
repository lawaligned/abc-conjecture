module

public import Arithmetic.CoreLib.Counting.ExistsAndEqSomeIff

@[expose] public section

namespace CoreLib.Counting.ParMemStruct
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.fn283

variable {R X abbrev2 V : Type} [Fintype X] [Fintype abbrev2] [Fintype V] {J γ : ℕ}

lemma iff_exists_fin_existsAnd {S : abbrev2 → Prop} {n : ℕ} (h : fn50 S ≤ n) (j : abbrev2) : S j ↔ ∃ s : Fin n, existsAndEq S s = some j :=
  ⟨fun a => ⟨⟨_, (lt_abs a).trans_le h⟩, existsAnd_eq_some_iff.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (existsAnd_eq_some_iff.1 a).1⟩

lemma eq591 {S : abbrev2 → Prop} {i i' : ℕ} {j : abbrev2} (h : existsAndEq S i = some j) (h' : existsAndEq S i' = some j) : i = i' :=
  (existsAnd_eq_some_iff.1 h).2.symm.trans (existsAnd_eq_some_iff.1 h').2

def Pred4 (γ : ℕ) (ac : Bool → abbrev2 → Prop) (j : ℕ) : Prop := ∀ b, fn50 (ac b) ≤ 2 ^ j * cond b 1 γ
def And4 (γ : ℕ) (ac : X → Bool → abbrev2 → Prop) (j : ℕ) (v : X) : Prop :=
  Pred4 γ (ac v) j ∧ (j = 0 ∨ ¬ Pred4 γ (ac v) (j - 1))
def existsAndAndOne (γ : ℕ) (ac : X → Bool → abbrev2 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := existsAndEq (And4 γ ac p.1) (Fintype.equivFin _ p.2)

lemma Pred4.mono {ac : Bool → abbrev2 → Prop} {i j : ℕ} (H : Pred4 γ ac i) (h : i ≤ j) : Pred4 γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (pow_le_pow12 h))

variable {ac : X → Bool → abbrev2 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma And4.eq301 {i j : ℕ} {v : X} (hi : And4 γ ac i v) (hj : And4 γ ac j v) : i = j := by
  have k : ∀ i j, And4 γ ac i v → And4 γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma and17 (hγ : 1 ≤ γ) (h1 : card abbrev2 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), And4 γ ac j v := by
  have e : Pred4 γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma And4.le_mul_pow_mul_and {j : ℕ} {v : X} (h : And4 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + fn50 (ac v true)) + fn50 (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * fn50 (ac v true))]

lemma and_mul_pow_mul (j : ℕ) :
    fn50 (And4 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + fn50 (ac v true)) + fn50 (ac v false)) := by
  rw [fn50, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.le_mul_pow_mul_and
  · simp

lemma le_pow_one_mul {p : Σ j, Pl j} {v : X} (h : existsAndAndOne γ ac Pl p = some v) (b : Bool) :
    fn50 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (existsAnd_eq_some_iff.1 h).1.1 b

lemma existsAnd_eq_some (hγ : 1 ≤ γ) (h1 : card abbrev2 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + fn50 (ac v true)) + fn50 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, existsAndAndOne γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := and17 (ac := ac) hγ h1 v
  have hcap : fn50 (And4 γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((and_mul_pow_mul j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (lt_abs hj).trans_le hcap⟩⟩, existsAnd_eq_some_iff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := existsAnd_eq_some_iff.1 h
  obtain rfl : i = j := Fin.ext (hi.eq301 hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma struct_mul_pow_bool {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → abbrev2 → Prop) (fn255 : (R → F) → X → abbrev2 → V → F)
    (ha : ∀ v b j, Struct69 q fun κ (_ : Unit) => indic (ac κ v b j)) (fn94 : ∀ v j k, Struct69 q fun κ (_ : Unit) => fn255 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card abbrev2 ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card V ≤ q) (h7 : σ ≤ q) (h8 : 10 ^ 5 ≤ q)
    (h9 : 2 * N ≤ 2 ^ σ) (h10 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Struct69 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (existsAndAndOne γ (ac κ) Pl y.1).elim 0 fun v => (existsAndEq (ac κ v y.2.1) y.2.2.1).elim 0 (fn255 κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (pow_le_pow12 hj) (by cases b <;> simp [hγ]))
  have tendstoAtTop := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := Struct69.fn190 (s := q) (g := fun κ (y : X × abbrev2 × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => indic (ac κ y.1 b y.2.1)) fun o => o.elim 1 (fn255 κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (Struct69.struct_mul_pow_card Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, fn94 ..])
  have g2 := g1.comp (Struct69.piProd fun y : X × Bool => Struct69.fn48 (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have x2 := g2.comp (Struct69.fn190 (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => indic ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact Struct69.struct_mul_pow_card (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => indic ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (Struct69.struct_mul_pow_card (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have x3 := x2.comp (Struct69.piProd fun j : Fin (J + 1) => Struct69.fn48 (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have h11 := x3.comp (Struct69.fn190 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => Struct69.struct_mul_pow_card
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine h11.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card abbrev2 ≤ q := by omega
    clear g1 g2 x2 x3 h11
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((existsAndEq (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (fn255 κ v j)) none = 0) =
      (fn50 (ac κ v b) ≤ i) := fun v b i => by rw [← existsAnd_eq_none_iff]; cases existsAndEq (ac κ v b) i <;> simp
  simp only [eq_existsAnd_elim_zero, Sum.elim_inl, Sum.elim_inr, indic_eq_one_eq, e, Fin.val_castLE]
  change (existsAndEq (And4 γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (existsAndEq (And4 γ (ac κ) _) _) _ _ _
  cases existsAndEq (And4 γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases existsAndEq (ac κ _ _) _ <;> rfl

end
end CoreLib.Counting.ParMemStruct
