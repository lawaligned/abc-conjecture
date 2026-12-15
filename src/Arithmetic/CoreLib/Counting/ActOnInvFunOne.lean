module

public import Arithmetic.CoreLib.Counting.EqSome

@[expose] public section

namespace CoreLib.Counting.Place2
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def Imp7 (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → encode (fun t => c o (some t)) < B

lemma Imp7.fn240 {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : Imp7 B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : EqSomeImpEqSome Ψ) : Imp7 B (fn240 Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := eq_some3 e
  rw [eq587 hΨ c ho] at e ⊢
  exact h o e

lemma eq_gt_eq14 (σ : J ≃ J) (p : J → Prop) : fn50 (fun s => p (σ s)) = fn50 p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma sum_eq_gt_eq2 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, fn50 (fun a => p (g, a)) = fn50 p := by
  simp only [fn50, card_filter, Fintype.sum_prod_type]

def actOnInvFunOne {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := actOn (invFunEncodeLemma_prj b s.1)

lemma le_fin_eq_gt {π : ℕ} {γ : Fin b → F} (h : encode γ < B) :
    π ≤ fn50 fun s : Fin B × Fin π => actOnInvFunOne b s = actOn γ := by
  rw [← abs_eq3]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg actOn (eq_invFun rfl).symm⟩)

lemma eq573 {γ γ' : Fin b → F} (h : actOn γ = actOn γ') : γ = γ' := funext (eq_actOn_iff_none.1 h).2

section
variable {And3 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def aux26 (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → BoolCube T) (c : BoolCube T × J → Option (Fin b) → F) :
    BoolCube T × J → Option (BoolCube T × (J ⊕ J')) :=
  aux31 d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma aux_ne_none2 {k : BoolCube T → J → Option (Fin b) → F} {c : BoolCube T × J → Option (Fin b) → F}
    {φ : BoolCube T → J → Option (J ⊕ J')} (h : ∀ g, Eq10 (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → BoolCube T)
    (o : BoolCube T × J) (e : c o none = 1) : aux31 d φ o ≠ none := by
  simpa [aux31] using (h o.1).total o.2 e

lemma and_eq_gt_eq (h1 : ∀ k c, NoneEqOne B q k c → And3 k c) (h2 : ∀ k c, And3 k c → Eq10 k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, S''LeImp e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → BoolCube T)
    {c : BoolCube T × J → Option (Fin b) → F} (hc : Imp7 B c) :
    (∀ g, And3 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ EqSomeImpEqSome (aux26 φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → aux26 φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * fn50 (fun s => fn240 (aux26 φ σ (shift e m ι) c) c (g, s) = actOn γ) ≤
      ∑ j ∈ range m, fn50 (fun a => c (g - ι j, a) = actOn γ) + m * m := by
  have g1 : ∀ g, And3 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [eq_gt_eq14 _ fun a => c (g, a) = actOn γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, EqSomeImpEqSome.aux31 fun g => (g2 g).inj, aux_ne_none2 g2 _, fun γ g => ?_⟩
  exact (mul_eq_gt_aux e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => eq_gt_eq14 _ fun a => c (g - ι j, a) = actOn γ))
end

abbrev Aux (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem aux17 {c₁ : ℕ} (hM : FintypeZeroLtImpExists c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (And3 : (BoolCube T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (BoolCube T × Fin B × Fin π → Option (Fin b) → F) → BoolCube T × Fin B × Fin π →
        Option (BoolCube T × Aux (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : BoolCube T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | encode (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, encode (k o) < B) → And3 (fun o => actOn (k o)) ∧ EqSomeImpEqSome (Ψ fun o => actOn (k o)) ∧
          (∀ o, Ψ (fun o => actOn (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => actOn (k o)) o = some (g, .inl (.inl (.inl s))) → encode (k o) = s.1) ∧
      BoolCubeImpEq (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) And3 Ψ := by
  obtain ⟨c, hS⟩ := eq9 hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have tendstoAtTop : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have h6 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have powMulField : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, And3, φ, s1, -, x2, x3, x4⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (tendstoAtTop ▸ h6) (tendstoAtTop ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (tendstoAtTop.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, x5⟩ := aux353 (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := eq_and_eq_of_exists (show T / 2 + (T - T / 2) = T by omega)
  have eq44 := ((x4.sorted x5).aux31 (shift e (2 ^ (T / 2)) ι₁)).aux6
    (((x4.sorted x5).aux31 (shift e (2 ^ (T - T / 2)) ι₂)).aux6 ((x4.eq407 (actOnInvFunOne b)).aux31 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [tendstoAtTop]; gcongr; omega), fun k x6 x7 => ?_, eq44.mono ?_⟩
  swap
  · simp only [tendstoAtTop, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have h8 := Nat.mul_le_mul_left (B * π) a1
    have h9 := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 h8 h9 ⊢
    nlinarith
  have relAlgDef : Imp7 B fun o => actOn (k o) := fun o _ => x7 o
  obtain ⟨g1, oneLe7, t1, n1⟩ := and_eq_gt_eq x2 x3 hσ (Nat.two_pow_pos (T / 2)) ι₁ relAlgDef
  have l1 := relAlgDef.fn240 oneLe7
  obtain ⟨g2, addLePow, t2, x8⟩ := and_eq_gt_eq x2 x3 hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have field51 := l1.fn240 addLePow
  set Ψ₁ := aux26 φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => actOn (k o)
  set x₁ := fn240 Ψ₁ fun o => actOn (k o)
  set Ψ₂ := aux26 φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := fn240 Ψ₂ x₁
  have h10 : ∀ g, And3 (actOnInvFunOne b) fun a => x₂ (g, a) := fun g => x2 _ _ ⟨fun a => field51 (g, a), fun γ hγ => by
    have e0 : ∑ g, fn50 (fun a => actOn (k (g, a)) = actOn γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [sum_eq_gt_eq2 fun o => actOn (k o) = actOn γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← abs_eq3]
      exact (card_le_card fun o ho => by simpa using congrArg encode (eq573 (mem_filter.1 ho).2)).trans (x6 ⟨_, hγ⟩)
    have e1 := le_add22 (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (x8 γ) g
    have e2 := le_fin_eq_gt (π := π) hγ
    have h11 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h14 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at h11 ⊢; omega
    rw [tendstoAtTop]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have x9 := fun g => x3 _ _ (h10 g)
  refine ⟨⟨g1, g2, h10⟩, oneLe7.aux6 (addLePow.aux6 (EqSomeImpEqSome.aux31 fun g => (x9 g).inj)), fun o => aux_ne_none (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (eq587 oneLe7 _ hp) none
    exact aux_ne_none (t2 p a1) fun p' hp' => aux_ne_none2 x9 _ _ ((congrFun (eq587 addLePow _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (aux_eq_some_inl.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (aux_eq_some_inl.1 h)
    have := ((eq587 addLePow x₁ hp').trans (eq587 oneLe7 _ hp)).symm.trans ((x9 p'.1).key _ _ (aux_eq_some_iff.1 h).1).1
    rw [eq573 this, encode_invFun_eq_prj (s.1.2.trans_le hb)]

end
end CoreLib.Counting.Place2
