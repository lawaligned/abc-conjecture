module

public import Arithmetic.CoreLib.Counting.EqElimEqGtEq
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma eq566 (α : Type) [Fintype α] : ∃ c : Equiv.Perm α, ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, h, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma eq_of_exists_perm2 {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z => eq566 {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c (v p) ⟨p, rfl⟩).2,
    fun β w h p q e => hc (v p) _ (fun q => w q) (fun ⟨q, e⟩ => ?_) ⟨p, rfl⟩ ⟨q, e⟩⟩
  generalize v p = z at e
  subst e
  exact h q

abbrev fn140 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace fn140
variable {C A Pl U : Type} {T T' l : ℕ} (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (arg : C → A → BoolCube T × (Pl ⊕ U))

def fn154 : fn140 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def offPart : fn140 C A Pl U → BoolCube T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def fn132 (ρ : Equiv.Perm A) : Equiv.Perm (fn140 C A Pl U) := ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def eqGt4 : fn140 C A Pl U × BoolCube T' → Option A → Option (Option (Pl × BoolCube T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma eqGt_one_eq_some (o : Pl × BoolCube T') :
    ∃! p : (fn140 C A Pl U × BoolCube T') × Option A, eqGt4 p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨c | _ | p | p, g⟩, _ | i⟩ <;> simp [eqGt4]
  rintro rfl
  simp

variable (x : Pl × BoolCube T' → Term l)
def logRatio (u : BoolCube T → U → F) : Option (Pl ⊕ U) → BoolCube T' → Term l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def fn252 (u : BoolCube T → U → F) (p : fn140 C A Pl U) (g : BoolCube T') : Term l := logRatio ε x u (fn154 arg p) (g + offPart ε arg p)
def fn193 (u : BoolCube T → U → F) : fn140 C A Pl U × BoolCube T' → Option A → Term l
  | (p, g), none => fn252 ε arg x u p g
  | (.inl c, g), some r => fn252 ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure Deduction (σ : Equiv.Perm (fn140 C A Pl U)) (ρ : Equiv.Perm A) (a : fn140 C A Pl U × BoolCube T' → Option A → Term l) :
    Prop where
  sat : ∀ v i, IsSaturated x (eqGt4 v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (offPart ε arg p - offPart ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (fn132 ρ p, g) (some r)

variable {σ : Equiv.Perm (fn140 C A Pl U)} {ρ : Equiv.Perm A}
lemma arg_injective : (fn193 ε arg x).Injective := fun u u' e => by
  ext G j
  simpa [fn193, fn252, logRatio, fn154, offPart] using congrFun₃ e (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2

lemma deduction_arg (s1 : ∀ p, fn154 arg (σ p) = fn154 arg p) (u : BoolCube T → U → F) : Deduction ε arg x σ ρ (fn193 ε arg x u) where
  sat := by rintro ⟨c | _ | p | p, g⟩ (_ | i) <;> simp [eqGt4, IsSaturated, fn193, fn252, logRatio, fn154, offPart]
  own c t g := rfl
  var p g := by simp only [fn193, fn252, s1, add_assoc, sub_add_cancel]
  fac := by rintro (c | c) g r <;> rfl

variable {ε arg x} in
lemma Deduction.eq_arg_eq_gt {a} (h : Deduction ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : fn140 C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, fn154 arg q = fn154 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = fn193 ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  generalize hu : (fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2) = u
  have k : ∀ p g, a (p, g) none = fn140.fn252 ε arg x u p g := fun p g => by
    have e1 := s2 _ (fun q => a (q, g + offPart ε arg p - offPart ε arg q) none)
      (fun q => by rw [h.var]; congr 2; abel) p (.inr (fn154 arg p)) rfl
    simp only [add_sub_cancel_right, show offPart ε arg (.inr (fn154 arg p)) = 0 from rfl, sub_zero] at e1
    have e2 := h.sat (.inr (fn154 arg p), g + offPart ε arg p) none
    rw [e1, fn140.fn252]
    generalize fn154 arg p = v at e2 ⊢
    rcases v with _ | o | j
    exacts [e2, e2, by ext q; simp [logRatio, ← hu]]
  ext1 ⟨p, g⟩
  ext1 i
  rcases i with _ | r
  · exact k p g
  rcases p with ⟨c, t⟩ | v
  · exact (r2 _ (fun t => a (.inl (c, t), g) (some r)) (fun t => h.fac _ g r) t r).trans ((h.own c r g).trans (k _ g))
  · have := h.sat (.inr v, g) (some r)
    rcases v with _ | o | j <;> exact this

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_eq_sum10 (s1 : ∀ p, fn154 arg (σ p) = fn154 arg p)
    (s2 : ∀ (β : Type) (w : fn140 C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, fn154 arg q = fn154 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (fn140 C A Pl U × BoolCube T' → Option A → Term l) → GroupRing) :
    ∑ u, Φ (fn193 ε arg x u) = ∑ a, indic (Deduction ε arg x σ ρ a) * Φ a :=
  Fintype.sum_of_injective _ (arg_injective ε arg x) _ _
    (fun a ha => by rw [indic_eq_zero fun h => ha ⟨_, (h.eq_arg_eq_gt s2 r2).symm⟩, zero_mul])
    fun u => by rw [indic_eq_one (deduction_arg ε arg x s1 u), one_mul]

lemma prod_eq_gt_arg (φ : C → (A → F) → GroupRing) (t₀ : A) (u : BoolCube T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => fn193 ε arg x u (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r => Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_comm.trans ?_
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => congrArg _ (funext fun r => ?_)
  have : ε (g + (ε.symm (arg c r).1).1, q + (ε.symm (arg c r).1).2) = ε (g, q) + (arg c r).1 := by
    rw [← Prod.mk_add_mk, map_add, ε.apply_symm_apply]
  rcases e : (arg c r).2 with o | o <;> simp [fn193, fn252, logRatio, fn154, offPart, e, this]

end fn140
end
end CoreLib.Counting.NSAux
