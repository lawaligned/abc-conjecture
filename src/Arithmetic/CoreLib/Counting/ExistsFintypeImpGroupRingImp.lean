module

public import Arithmetic.CoreLib.Counting.F670928AddEq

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

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def ExistsFintypeImpGroupRingImp (s a : ℕ) (f : (ι → F) → GroupRing) (g : (κ → F) → GroupRing) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → GroupRing) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ DefStructImp s L ∧
    (∀ x, ExistsSignTypeEq (L x)) ∧ (∀ k, Unary (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def ExistsFintypeImpEq (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → GroupRing) : Prop :=
  ExistsFintypeImpGroupRingImp s a (fun x : ι ⊕ μ → F => indic ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def paired (f : (ι → F) → GroupRing) (g : (κ → F) → GroupRing) (x : ι ⊕ κ → F) : GroupRing :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def fn124 (Q : Type) [Fintype Q] (f : (ι → F) → GroupRing) (x : Q × ι → F) : GroupRing := ∏ q, f fun i => x (q, i)

lemma unary_eq_gt2 {f : (κ → F) → F} (hf : Unary f) {r : (ι → F) → κ → F} (hr : ∀ k, Unary (r · k)) :
    Unary fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace ExistsFintypeImpGroupRingImp
variable {f f' : (ι → F) → GroupRing} {g : (κ → F) → GroupRing} {g' : (κ' → F) → GroupRing}

lemma mono (H : ExistsFintypeImpGroupRingImp s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : ExistsFintypeImpGroupRingImp s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, aux523 p h1, o⟩

lemma congr (H : ExistsFintypeImpGroupRingImp s a f g) (e : ∀ x, f' x = f x) : ExistsFintypeImpGroupRingImp s a f' g := by rwa [funext e]

lemma ofData [IsEmpty κ] (H : DefStructImp s f) (hf : ∀ x, ExistsSignTypeEq (f x)) (hg : ∀ y, g y = 1) : ExistsFintypeImpGroupRingImp s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, eq_gt_eq_gt11 H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : ExistsFintypeImpGroupRingImp s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, Unary (ρ · i)) :
    ExistsFintypeImpGroupRingImp s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, Unary fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).eq_gt_eq_gt2 Sum.inl, .aux45 _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => unary_eq_gt2 (l k) hl, fun x => e _⟩

lemma target (H : ExistsFintypeImpGroupRingImp s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, Unary (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    ExistsFintypeImpGroupRingImp s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => unary_eq_gt2 (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : ExistsFintypeImpGroupRingImp s a f g) (H' : ExistsFintypeImpGroupRingImp s' a' f' g') :
    ExistsFintypeImpGroupRingImp (s + s') (a + a') (fun x => f x * f' x) (paired g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', x2, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (eq_gt_eq_gt11 p (Sum.map id .inl)).mul (eq_gt_eq_gt11 p' (Sum.map id .inr)),
    fun _ => (sg _).mul (x2 _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).eq_gt_eq_gt2 _, (l' k).eq_gt_eq_gt2 _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_eq_eq]
  simp only [e x, e' x, sum_mul_sum, e1, e2, paired, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma aux16 [Fintype μ] {f : (ι ⊕ μ → F) → GroupRing} (H : ExistsFintypeImpGroupRingImp s a f g) :
    ExistsFintypeImpGroupRingImp s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    eq_gt_eq_gt11 p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).eq_gt_eq_gt2 _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_eq_eq]
  simp only [e1, e]

lemma aux5 (Q : Type) [Fintype Q] (H : ExistsFintypeImpGroupRingImp s a f g) : ExistsFintypeImpGroupRingImp (card Q * s) (card Q * a) (fn124 Q f) (fn124 Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, card_mul_eq_gt_prod fun q : Q => eq_gt_eq_gt11 p (Sum.map (q, ·) (q, ·)),
    fun _ => ExistsSignTypeEq.aux5 fun _ => sg _, fun k => (l k.2).eq_gt_eq_gt2 _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [fn124, e, e1, ← prod_mul_distrib, ← sum_prod_eq_prod, ← eq_gt_eq_sum]

lemma existsFintype_zero_boolCube_imp (T : ℕ) (H : ExistsFintypeImpGroupRingImp s a f g) :
    ExistsFintypeBoolCubeImpGroupRing s 0 a (fun x : BoolCube T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, ExistsFintypeBoolCube.loc2 p, fun _ => ExistsSignTypeEq.aux5 fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_prod_eq_prod]

lemma eq_gt3 (H : ExistsFintypeImpGroupRingImp s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, Unary (ρ · i)) :
    ExistsFintypeImpGroupRingImp (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : Unary fun x : ι' ⊕ Unit → F => x (.inr ()) := .aux45 _
  have Z : ExistsFintypeImpGroupRingImp 1 0 (fun x : ι' ⊕ Unit → F => indic (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    ofData (one_eq_gt_indic v v v fun a _ _ => a = 0) (fun _ => ExistsSignTypeEq.indic _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).aux16.target (fun y k => y (.inr k)) (fun _ => .aux45 _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_indic_eq_mul_eq2]

lemma eq520 {α1 : Type} {g'' : (α1 → F) → GroupRing} (H : ExistsFintypeImpGroupRingImp s a f (paired g (paired g' g''))) :
    ExistsFintypeImpGroupRingImp s a f (paired (paired g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .aux45 _) fun _ => (mul_assoc ..).symm

lemma add13 {r : ℕ} (H : ExistsFintypeImpGroupRingImp s a f (paired g (fn124 (Fin r) g))) : ExistsFintypeImpGroupRingImp s a f (fn124 (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .aux45 _) fun y => by
    simp only [paired, fn124, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end ExistsFintypeImpGroupRingImp

lemma ExistsFintypeImpEq.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → GroupRing} {g : (κ → F) → GroupRing} {g' : (κ' → F) → GroupRing}
    (H : ExistsFintypeImpEq s a φ g) (H' : ExistsFintypeImpGroupRingImp s' a' f g') :
    ExistsFintypeImpGroupRingImp (s + s') (card μ + (a + a')) (fun x => f (φ x)) (paired g g') :=
  (ExistsFintypeImpGroupRingImp.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .aux45 _)).aux16.congr
    fun x => (sum_indic_eq_mul_eq2 (φ x) f).symm

end
end CoreLib.Counting.NSEq8
