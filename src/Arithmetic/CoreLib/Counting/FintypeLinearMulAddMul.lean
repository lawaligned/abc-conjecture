module

public import Arithmetic.CoreLib.Counting.UnaryExt

@[expose] public section

namespace CoreLib.Counting.NSEq8
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

def FintypeLinearOrderFintype (N v h s a : ℕ) {X : Type} (P : (X → F) → GroupRing) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (f3 : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, Imp4 (fun p => encode fun b => x (p, f3 b)) (σ x)) ∧ ExistsFintypeImpEq s a (aux21 σ) P

lemma fintypeLinear_mul_add_mul {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    FintypeLinearOrderFintype N v h (N * (5 * (h + τ) + 3)) (N * τ) (eqGt12 (J := Fin (2 * N)) (finAbbrevEq := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ f3 hI fn94 => perm_imp_eq_gt f3 hI hN fn94

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → GroupRing} {P₂ : (X₂ → F) → GroupRing}

def auxExtOne (σ : (fn3 (2 ^ h + B) β × finOptionAbbrevEqFin L h Kv → F) → Equiv.Perm (fn3 (2 ^ h + B) β))
    (x : One3 G B β × finOptionAbbrevEqFin L h Kv → F) (y : One3 G (2 ^ h + B) β × finOptionAbbrevEqFin L h Kv) : F :=
  aux21 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def toLexOneDef {W : Type} (a : One3 G B β × W → F) (z : Pred12 G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def auxToLexOne {W : Type} (π : (Pred12 G B × Fin (β + 1) × W → F) → Equiv.Perm (Pred12 G B)) (a : One3 G B β × W → F)
    (y : One3 G B β × W) : F := aux21 π (toLexOneDef a) (y.1.1, y.1.2, y.2)

lemma existsFintype_add_one_mul {σ : (fn3 (2 ^ h + B) β × finOptionAbbrevEqFin L h Kv → F) → Equiv.Perm (fn3 (2 ^ h + B) β)}
    (H : ExistsFintypeImpEq s₁ a₁ (aux21 σ) P₁) :
    ExistsFintypeImpEq ((G + 1) * s₁) ((G + 1) * a₁) (auxExtOne (G := G) σ) (fn124 (Fin (G + 1)) P₁) := by
  refine (((ExistsFintypeImpGroupRingImp.aux5 (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : One3 G B β × finOptionAbbrevEqFin L h Kv ⊕ One3 G (2 ^ h + B) β × finOptionAbbrevEqFin L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(unary_ext g i).eq_gt_eq_gt2 Sum.inl, .aux45 _]
  · simp only [fn124, prod_indic_eq_indic, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact indic_eq_indic ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma existsFintype_auxTo {W : Type} {π : (Pred12 G B × Fin (β + 1) × W → F) → Equiv.Perm (Pred12 G B)}
    (H : ExistsFintypeImpEq s₂ a₂ (aux21 π) P₂) : ExistsFintypeImpEq s₂ a₂ (auxToLexOne π) P₂ := by
  refine (ExistsFintypeImpGroupRingImp.comp H (fun (x : One3 G B β × W ⊕ One3 G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .aux45 _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact indic_eq_indic ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_one_finOption_le (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (One3 G B β × finOptionAbbrevEqFin L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma eq_indic_inrNone_curry_of_le (H₁ : FintypeLinearOrderFintype (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : FintypeLinearOrderFintype ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (One3 G B β × finOptionAbbrevEqFin L h Kv → F) → GroupRing,
      ExistsFintypeImpGroupRingImp (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (fn124 (Fin r) (paired (fn124 (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, LtImpLt (r ≤ ·.1.1) x.curry → Φ x = indic (InrNoneEq x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := eq_indic_inrNone_curry (I := One3 G B β) (finAbbrevEq := Fin L × Fin h) (Kv := Kv)
    have := card_one_finOption_le (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (One3 G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (One3 G B β × finOptionAbbrevEqFin L h Kv) := by
      rw [Fintype.card_prod (One3 G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (ExistsFintypeImpGroupRingImp.ofData h1 h2 fun _ => by simp [fn124]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, oneLe7, addLePow⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (fn3 (2 ^ h + B) β) (finOptionAbbrevEqFin L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (Pred12 G (2 ^ h + B)) (Fin (β + 1) × finOptionAbbrevEqFin L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := card_one_finOption_le (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((existsFintype_add_one_mul s2).use ((existsFintype_auxTo p2).use oneLe7)).eq520.add13.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : Struct10 ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => auxExtOne σ x (toLex (u, i), t))
        (π (toLexOneDef (auxExtOne σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (toLexOneDef (auxExtOne σ x))⟩
    exact (addLePow (auxToLexOne π (auxExtOne σ x)) (P.spec.2 hx)).trans (indic_eq_indic P.spec.1)

variable {J finAbbrevEq : Type} [Fintype J] [Fintype finAbbrevEq]

def fn38 (f : One3 G B β → Option J) (f' : Fin L × Fin h → Option finAbbrevEq) (x : J × (finAbbrevEq ⊕ Kv) ⊕ Unit → F)
    (y : One3 G B β × finOptionAbbrevEqFin L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma unary (f : One3 G B β → Option J) (f' : Fin L × Fin h → Option finAbbrevEq) (y : One3 G B β × finOptionAbbrevEqFin L h Kv) :
    Unary (fn38 f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold fn38
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .aux45 _]
  exacts [.const _, .aux45 _]

lemma indic_inrNone_elim_zero {f : One3 G B β → Option J} {f' : Fin L × Fin h → Option finAbbrevEq} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (finAbbrevEq ⊕ Kv) → F) : indic (InrNoneEq (fn38 f f' (Sum.elim x 0)).curry) = Deduction x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine indic_eq_indic ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, fn38, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, fn38]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma existsFintype_one_add_pow (H₁ : FintypeLinearOrderFintype (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : FintypeLinearOrderFintype ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (tendstoAtTop : card J ≤ (G + 1) * (B + 1) * (β + 1)) (fn94 : card finAbbrevEq + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    ExistsFintypeImpGroupRingImp (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (Deduction (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (fn124 (Fin L) (paired (fn124 (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, oneLe7, addLePow⟩ := eq_indic_inrNone_curry_of_le (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := One3 G B β) (by simpa using tendstoAtTop)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option finAbbrevEq) (β := Fin L × Fin h) (by simpa using fn94)
  refine (oneLe7.eq_gt3 _ (unary (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [addLePow _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (indic_inrNone_elim_zero (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end CoreLib.Counting.NSEq8
