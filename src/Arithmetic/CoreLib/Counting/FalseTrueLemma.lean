module

public import Arithmetic.CoreLib.Counting.MaskOneDef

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

namespace NSAnd2

def fn243 : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def falseTrueLemma : Fin 4 → Bool := ![false, false, true, true]
lemma condZero_falseTrue_eq : ∀ s, condZeroOne (fn243 s) (falseTrueLemma s) = s := by decide
lemma falseTrue_condZero_eq : ∀ v b, falseTrueLemma (condZeroOne v b) = b := by decide

section Sec106
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def EqNoneEq (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = fn48 (m none · = 1) d k) ∧ ∀ b j, u b j = fn48 (m (some b) · = 1) d (ε b j)

lemma indic_eqNone_eq_gt (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (indic (∀ v, EqNoneEq ε m (d v) L fun b => u (condZeroOne v b)) : GroupRing) =
      indic (Pred29 m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indic_eq_indic2 (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => fn48 (m none · = 1) (d 0) k,
    fun s j => fn48 (m (some (falseTrueLemma s)) · = 1) (d (fn243 s)) (ε (falseTrueLemma s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (eq_of_eq_one (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (eq_of_eq_one (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : condZeroOne v b = condZeroOne v' b)).trans ((h v').2 b k)
  · exact (eq_of_eq_one (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [falseTrue_condZero_eq]
    refine (eq_of_eq_one (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := condZero_falseTrue_eq (condZeroOne v b)
    rwa [falseTrue_condZero_eq] at this
  · have := (ha (fn243 s)).2 (falseTrueLemma s) j
    simpa only [condZero_falseTrue_eq] using this

lemma indic_pred_mul_prod (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → GroupRing) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, indic (EqNoneEq ε m d L fun b => u (condZeroOne v b)) * T v d =
      ∑ d : Fin 4 → J → F, indic (Pred29 m d) * ∏ v, T v (d v) := by
  simp only [← sum_prod_eq_prod, prod_mul_distrib, prod_indic_eq_indic, ← indic_eqNone_eq_gt ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end Sec106

def fam (x w : ℕ) (b : Bool) : Grid x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma fam_false_eq_add {x w : ℕ} (j : Grid x w) : (fam x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma fam_true_eq_add {x w : ℕ} (j : Grid x w) : (fam x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def And4 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma And4.eq569 {w c c' P : ℕ} (h : And4 w c P) (h' : And4 w c' P) : c = c' := by
  have k : ∀ {a b}, And4 w a P → And4 w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma sum_fin_add_one_indic_and_groupRing {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (indic (And4 w c P) : GroupRing) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_indic_eq_indic2 (p := True) (fun _ _ => trivial) fun _ => ?_).trans indic_true_eq_one
  have hc : And4 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.eq569 hc)⟩

namespace ImpImp4
variable {E fn298 Y α1 eqGtOneSubWindowInd : Type} [Fintype E] [Fintype α1] [Fintype fn298] [Fintype eqGtOneSubWindowInd] (S : ImpImp4 (eqGtOneSubWindowInd → F) E fn298 Y)
  {x w N : ℕ} (i : ℕ) (Q : fn298 → ℕ → Prop) (q : α1 × eqGtOneSubWindowInd ⊕ Fin N ↪ Fin w)

def field39 (c : ℕ) (v : Fin 4) (cd : α1 → eqGtOneSubWindowInd → F) (L : Fin N → F) (y : α1 → Y → F) (u : Bool → Grid (x + 1) w → F) :
    GroupRing := indic (S.EqGtFlag Q cd ∧ And4 w c (wt (S.maskOneDef cd (some false)))) *
  ∑ d : α1 × E → F, indic (EqNoneEq (fam (x + 1) w) (S.maskOneDef cd) d L u) * S.eq16 i v cd y d

def ring (e : α1 × Y → Grid x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ Grid x w ⊕ Bool × Grid (x + 1) w → F) : GroupRing :=
  indic (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.field39 i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : α1 × Y → Grid x w}
lemma eq579 {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have k := (aux517 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (aux517 (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.eq569 k')

lemma inr_eq_zero (hm : ∀ cd : α1 → eqGtOneSubWindowInd → F, wt (S.maskOneDef cd (some false)) + wt (S.maskOneDef cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (aux517 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((aux517 (left_ne_zero_of_mul hd)).2 b j).trans (eq_one_eq_zero ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [fam_false_eq_add, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [fam_true_eq_add]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma prod_ring_elim_eq (hw : 0 < w)
    (hm : ∀ cd : α1 → eqGtOneSubWindowInd → F, wt (S.maskOneDef cd (some false)) + wt (S.maskOneDef cd (some true)) ≤ x * w)
    (hN : ∀ cd : α1 → eqGtOneSubWindowInd → F, S.EqGtFlag Q cd → wt (S.maskOneDef cd none) ≤ N) (X : Fin 4 × Grid x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → Grid (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condZeroOne v p.1) p.2)) =
    S.fn212 i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (indic p : GroupRing) = indic p := fun p => by rw [prod_indic_eq_indic]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => indic_not_exists_eq 0 q q.injective fun a => ∑ u : Fin 4 → Grid (x + 1) w → F, ∏ v,
    S.field39 i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (condZeroOne v b) j, sum_comm, sum_eq_eq, fn212, ← eq_gt_eq_sum]
  refine sum_congr rfl fun cd _ => ?_
  simp only [field39, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← indic_mul_indic_eq_indic_and]
  by_cases hA : S.EqGtFlag Q fun b k => cd (b, k)
  swap
  · simp only [indic_eq_zero hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [sum_fin_add_one_indic_and_groupRing hw (by omega), mul_one, indic_pred_maskOne_mul, indic_pred_mul_prod _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma pow_mul_card_add [V : Val] (hS : S.Struct59 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card α1 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (α1 × E) + (x + 1) * w ≤ Z) (h4 : card (α1 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    fn163 (10 ^ 6 * (card fn298 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ Grid x w ⊕ Bool × Grid (x + 1) w
  let cd : (ι → F) → α1 → eqGtOneSubWindowInd → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, Unary (cd · b k) := fun _ _ => Unary.aux45 _
  have h6 : ∀ b k, Unary fun y : ι ⊕ α1 × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).eq_gt_eq_gt2 Sum.inl
  have p1 := card_mul_eq_gt fun k : Fin w => one_eq_gt_indic (ι := ι) (Unary.aux45 (.inl k)) (Unary.aux45 (.inl k)) (Unary.aux45 (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := add_eq_gt_indic (mul_card_add_one_mul_card_add hS lc Q) (card_add_card_add (hS.mask (some false)) lc
    (mul_card_add_one (a := fun y p => y (.inr p)) (fun _ => Unary.aux45 _) (And4 w c)))
  have x2 := card_add_card_add (hS.mask none) h6 (pow_mul_card_add_mul_add_pow (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => Unary.aux45 _) (fun _ => Unary.aux45 _) fun _ => Unary.aux45 _)
  have x3 := card_mul_eq_gt fun b : Bool => card_add_card_add (hS.mask (some b)) h6 (pow_mul_card_add_mul_add_pow (fam (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => Unary.aux45 _) (fun _ => Unary.aux45 _) fun _ => Unary.aux45 _)
  have x4 := card_eq_gt hS h6 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => Unary.aux45 _) fun _ => Unary.aux45 _
  refine aux523 (p1.mul (p2.mul (elim_of_card_add ((add_eq_gt_indic x2 x3).mul x4)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have h8 : (card fn298 + 1) * (card α1 + 1) ≤ (card fn298 + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 h8 ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card fn298) 1 U] at *
  omega
end ImpImp4
end NSAnd2
end
end CoreLib.Counting
