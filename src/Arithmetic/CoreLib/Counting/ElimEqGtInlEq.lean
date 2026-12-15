module

public import Arithmetic.CoreLib.Counting.FintypeCardLeImpLe
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
public import Arithmetic.CoreLib.Counting.FintypeImpStructOneEq

@[expose] public section

namespace CoreLib.Counting.Pred28
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

lemma eq_sum_eq_gt2 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma box2 [Val] {T : ℕ} {ι : Type} [Fintype ι] {Struct60 : Frame} {h i : ℕ} {p q : F670928AddEq} {f : (BoolCube T → ι → F) → GroupRing}
    (H : Box Struct60 h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box Struct60 h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma sum_le_mul_card {abbrev2 : Type} [Fintype abbrev2] {b : abbrev2 → ℝ} {act fl : abbrev2 → ℕ} {S : ℝ} {N w x σ n2 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * n2 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ n2) (h6 : card abbrev2 * N ≤ n2) (hΔ : Δ ≤ n2 * w)
    (hν : ν ≤ n2 * w) : ∑ t, b t ≤ 2 * (card abbrev2 * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ n2 * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w h6
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def eq58 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def elimEqGtInlEq (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma eq_gt_elim_elimEq (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (elimEqGtInlEq e q v)) = eq58 (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma eq_gt_one_eq_of_sum_boolCube {A : Type} [Fintype Q] [Fintype A] (f : (BoolCube T × Q → A → F) → GroupRing) :
    ∑ u : BoolCube T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def Pred12 {abbrev2 A bool2 : Type} [Fintype abbrev2] [Fintype bool2] (fl : Bool × Bool → bool2 → A) (σ : ℕ) (y : abbrev2 → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma eq_gt_indic_pred_of_existsFintype_mul [Val] [Fintype Q] {bool2 : Type} [Fintype bool2] {s : ℕ} {fn205 : ((X ⊕ A₁) ⊕ A₂ → F) → GroupRing} (h : fn163 s fn205)
    (e : Q → X → Y) (fl : Bool × Bool → bool2 → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × bool2) ≤ 2 ^ T) :
    ExistsFintypeUnitEq (4 * (10 ^ 5 * (card (Q × bool2) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : BoolCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F => indic (Pred12 fl σ fun (t : BoolCube T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : BoolCube T × Q, fn205 fun v => x t.1 (elimEqGtInlEq e t.2 v) := by
  refine ((ExistsFintypeBoolCube.aux5 fun c : Bool × Bool => ExistsFintypeBoolCube.ofData (eq_gt_indic_sum_of_field_pow (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × bool2) => x (.inr (p.1, fl c p.2))) (fun _ => .aux45 _) σ hT)).mul
    (ExistsFintypeBoolCube.loc2 (card_mul_eq_gt_prod fun q => eq_gt_eq_gt11 h (elimEqGtInlEq e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_indic_eq_indic, Pred12, eq_sum_eq_gt2, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma prodEq_mul_indic_eq [Fintype Q] {J finAbbrevEq Kv S : Type} (z : BoolCube T → Q × J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) (a b : BoolCube T → Q × S → F) :
    prodEqGtEq z * indic (a = b) = ∏ t, eqGt12 (fun j => one5 (fn251 z a b) t (.inl j)) *
      indic (∀ j, one5 (fn251 z a b) t (.inr (false, j)) = one5 (fn251 z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_indic_eq_indic, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (indic_eq_indic ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem fn124 [Val] {Struct60 : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : AbbrevTriEq} {p' : F670928AddEq}
    (HI : FintypeCardLeImpLe Struct60.D i p x w s C) (hF : Struct60.Flat i (i + 3) h) (Q J finAbbrevEq : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq]
    (hQ : card Q ≤ W) (tendstoAtTop : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card finAbbrevEq ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.Struct11 h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : Struct60.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (inrOneLemma : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ And3 : (BoolCube T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → And3 S) ∧
        Box Struct60 h (i + 3) p' fun y : BoolCube T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          indic (And3 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * prodEqGtEq y) :
    Box Struct60 h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (prodEqGtEq (T := T) (Q := Q) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Grid x w)) := by
  obtain ⟨A₁, A₂, J', bool2, bool, _, _, _, _, _, F₁, fn205, r, f₁, f₂, nm, addOneAddMulDef, x2, cF, cN, hL, x3, hr, E₁, E₂, hnm, x4⟩ :=
    HI J finAbbrevEq N k τ tendstoAtTop hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨And3, hG, hB⟩ := inrOneLemma J' x2
  choose b hb x5 using x4
  have h6 : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have h8 : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using addOneAddMulDef.trans (Nat.mul_le_mul_right _ h6)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ h6
  have h9 : card (BoolCube T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have h10 : card (Q × bool2) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans h6)
  have h11 : ∀ z, SupportedBetween 0 (i + 2) (fn205 z * eqGt12 (r z)) ∧ nrm Struct60.D (fn205 z * eqGt12 (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((x3 z).1.mono (by omega) le_rfl).mul (ExistsSignTypeEq.indic _).f670928, nrm_mul_le_nrm.trans ((mul_le_of_le_one_right
      (zero_le_nrm _ _) (nrm_indic_le_one _)).trans ((x3 z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → bool2 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine box2 (Box.add_sumPrimes_eqInl_add (m := m) (e := 3) _ (fun y p => r (fun v => y (elimEqGtInlEq eqEq p.1 v)) p.2) (fun p => (hr p.2).eq_gt_eq_gt2 _)
    (eq_gt_indic_pred_of_existsFintype_mul hL eqEq fl σ (h10.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine nrm_mul_le_nrm.trans ((mul_le_of_le_one_left (zero_le_nrm _ _) (nrm_indic_le_one _)).trans ?_)
    refine (nrm_prod_mem_le _ _).trans ((prod_le_prod₀ (fun _ _ => zero_le_nrm _ _) fun _ _ => (x3 _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs h9).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun _ _ => (x3 _).1.mono (by omega) (by omega))
  · have hc' : c + card (BoolCube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + Struct60.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ h9).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := indic_sumLe_and_sumLe (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono h6 cs) (hF.aux36 le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_imp_eq_card_pow_card, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) h8)) hc'
      (struct64 hp (Nat.mul_le_mul_right _ h9)) fun z => one5 (fn251 z.1 z.2.1 z.2.2)
    have R₂ := fintypeImp_struct_one_eq (T := T) (Q := Q) (c := c) (i := i + 2) (hF.aux36 (by omega) (by omega) le_rfl)
      (fun z a => fn205 (eq58 z a) * eqGt12 (r (eq58 z a))) (fun z a => nm (eq58 z a)) b (fun _ _ => h11 _)
      (m' := E * N * w) (by rw [card_imp_eq_card_pow_card, ZMod.card]; exact Nat.pow_le_pow_right two_pos h8)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_eq_sum_elim3 _) (fun _ y => Pred12 fl σ y)
      (fun z y => And3 fun t => r (eq58 (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y field34 x6 nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => prodEq_mul_indic_eq ..)
        fun z a a' => ?_
      · rw [eq_gt_elim]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (indic_eq_indic ?_) rfl
        rw [Pred12, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← eq_gt_one_eq_of_sum_boolCube]
        refine sum_congr rfl fun u _ => ?_
        simp only [prodEqGtEq, eq_gt_elim_elimEq, prod_mul_distrib, ← indic_mul_indic_eq_indic_and, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (sum_le_mul_card (Δ := Struct60.Δ) (ν := card (BoolCube T × Q) * card bool) (fun t => x5 _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ h9) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) x6)
        rw [eq_sum_eq_gt2, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [eq_sum_eq_gt2, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => field34 c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul h9 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_imp_eq_card_pow_card, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ h8) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ h8)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) tendstoAtTop)) _

end
end CoreLib.Counting.Pred28
