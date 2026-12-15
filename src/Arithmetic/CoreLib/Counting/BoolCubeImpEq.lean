module

public import Arithmetic.CoreLib.Counting.EqSomeImpEqSome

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

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma field_card_add_eq_gt_indic {B : Type} [Fintype B] {p : (BoolCube T → ι ⊕ B → F) → Prop} {q : (BoolCube T → ι → F) → Prop}
    (h : field30 s fun x => indic (p x)) (f : (BoolCube T → ι → F) → BoolCube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : field30 (card B + s) fun x => indic (q x) :=
  field182 (eq_gt_elim_of_field_card h) le_rfl fun x => (NS181.sum_indic_eq_indic _ (e x)).symm

lemma field_add_eq_gt_indic_and {p q : (BoolCube T → ι → F) → Prop} (h : field30 s fun x => indic (p x)) (h' : field30 s' fun x => indic (q x)) :
    field30 (s + s') fun x => indic (p x ∧ q x) := field182 (field_add_eq_gt h h') le_rfl fun _ => indic_and_eq_indic_mul_indic _ _

lemma field_card_mul_eq_gt_indic {I : Type} [Fintype I] {p : I → (BoolCube T → ι → F) → Prop} (h : ∀ i, field30 s fun x => indic (p i x)) :
    field30 (card I * s) fun x => indic (∀ i, p i x) := by
  have key : ∀ S : Finset I, field30 (#S * s) fun x => indic (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact field182 (fn186.loc (eq_gt_one2 (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact field182 (field_add_eq_gt_indic_and (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def ImpEqGt (Kv : Type) (s : ℕ) (And3 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  fn163 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => indic (And3 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = eqEq9 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def BoolCubeImpEq (Kv : Type) (s : ℕ) (And3 : (BoolCube T × J → C → F) → Prop)
    (Ψ : (BoolCube T × J → C → F) → BoolCube T × J → Option (BoolCube T × P)) : Prop :=
  field30 s fun x : BoolCube T → (J ⊕ P) × (C ⊕ Kv) → F => indic (And3 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = eqEq9 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma BoolCubeImpEq.mono {And3 : (BoolCube T × J → C → F) → Prop} {Ψ : (BoolCube T × J → C → F) → BoolCube T × J → Option (BoolCube T × P)}
    (h : BoolCubeImpEq Kv s And3 Ψ) (hs : s ≤ s') : BoolCubeImpEq Kv s' And3 Ψ := fn186.mono h hs

lemma ImpEqGt.aux31 {And3 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : ImpEqGt Kv s And3 φ) (d : P → BoolCube T) :
    BoolCubeImpEq Kv s (fun c => ∀ g, And3 fun a => c (g, a)) fun c => aux31 d fun g => φ fun a => c (g, a) := by
  refine field182 (field_eq_gt_prod (eq_gt_eq_gt11 h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_indic_eq_indic, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine indic_eq_indic (and_congr_right' ⟨fun H g p r => by rw [H, eqEq_aux_add_eq], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, eqEq_aux_add_eq]

def fn240 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  eqEq9 (fn33 Ψ) (c · t) o

lemma BoolCubeImpEq.aux6 [Fintype C] [Fintype Kv] {And3 : (BoolCube T × J → C → F) → Prop} {f3 : (BoolCube T × J' → C → F) → Prop}
    {Ψ : (BoolCube T × J → C → F) → BoolCube T × J → Option (BoolCube T × (J' ⊕ P))}
    {f4 : (BoolCube T × J' → C → F) → BoolCube T × J' → Option (BoolCube T × Q)} (h : BoolCubeImpEq Kv s And3 Ψ) (h' : BoolCubeImpEq Kv s' f3 f4) :
    BoolCubeImpEq Kv (card J' * (card C + card Kv) + (s + s')) (fun c => And3 c ∧ f3 (fn240 (Ψ c) c))
      fun c => aux6 (Ψ c) (f4 (fn240 (Ψ c) c)) := by
  have h1 := field_eq_gt_eq_gt (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => Unary.aux45 _
  have h2 := field_eq_gt_eq_gt (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => Unary.aux45 _
  refine field182 (field_card_add_eq_gt_indic (field_add_eq_gt_indic_and h1 h2) (fun x g i => eqEq9 (fn33 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), eqEq_aux_inl_eq, eqEq_aux_inr_eq]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => eqEq9 (fn33 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (eqEq_eq_eqEq_one _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => eqEq_eq_eqEq_one .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end CoreLib.Counting.Place2
