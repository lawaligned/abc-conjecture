module

public import Arithmetic.CoreLib.ExistsZeroLtAndLe.ExistsZeroPowSubPowerOf

@[expose] public section

open Finset

namespace CoreLib

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
  {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def EqImpEq (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop := ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (EqImpEq en v y y') := by
  unfold EqImpEq; infer_instance

theorem falseEq_eq_sum_prod (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    fn15 T (falseEqTrue2 en A) x = ∑ y : ∀ e, A e, ∏ v, ∑ w, if EqImpEq en v w y then T v (x v) w else 0 := by
  simp only [fn15, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have : (∀ v, EqImpEq en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [falseEqTrue2, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem ExistsImpEqGtDef.imp_eq_and_eq (h : ExistsImpEqGtDef S (falseEqTrue2 en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', EqImpEq en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if EqImpEq en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, falseEq_eq_sum_prod, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem ExistsImpEqGtDef.aux201 [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', EqImpEq en v y y' → a v x y = a v x y') (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    ExistsImpEqGtDef S (falseEqTrue2 en A) := by
  obtain ⟨y₀⟩ : Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, falseEq_eq_sum_prod]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs : EqImpEq en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl

theorem ExistsImpEqGtDef.existsImp_falseEq [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha : ∀ f x y y', EqImpEq en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : ExistsImpEqGtDef S (falseEqTrue2 en A) := by
  refine ExistsImpEqGtDef.aux201 (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v fn94 => dite_eq_right fn94.symm

theorem existsImp_falseEq_eq_gt {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    ExistsImpEqGtDef (falseEqTrue2 (fun e' => en (r e')) A) (falseEqTrue2 en B) := by
  have hι : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩ : Nonempty (∀ e, (∀ e' : {e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine ExistsImpEqGtDef.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩

theorem existsImp_falseEq2 (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) : ExistsImpEqGtDef (falseEqTrue2 en A) (falseEqTrue2 en B) :=
  existsImp_falseEq_eq_gt id fun e => by simpa [filter_eq'] using h e

abbrev Pred21 (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  ExistsImpEqGtDef S (falseEqTrue2 en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem Pred21.trivObj [Nonempty V] : Pred21 en (0 : (∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [fn15]⟩

theorem Pred21.one_one : Pred21 en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  ExistsImpEqGtDef.sub' (fun _ _ _ => 0) fun _ => by simp [falseEqTrue2]

theorem Pred21.mono (h : Pred21 en S n) (hn : ∀ e, n e ≤ n' e) : Pred21 en S n' :=
  h.trans (existsImp_falseEq2 (by simpa using hn))

protected theorem Pred21.tensorProd {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ} (h : Pred21 en S n)
    (h' : Pred21 en T n') : Pred21 en (tensorProd S T) fun e => n e * n' e := by
  have h1 : ExistsImpEqGtDef (tensorProd (falseEqTrue2 en fun e => Fin (n e)) (falseEqTrue2 en fun e => Fin (n' e)))
      (falseEqTrue2 en fun e => Fin (n e) × Fin (n' e)) :=
    ExistsImpEqGtDef.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [tensorProd, falseEqTrue2, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((ExistsImpEqGtDef.tensorProd h h').trans h1).trans (existsImp_falseEq2 (by simp))

protected theorem Pred21.aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ} (h : ∀ i, Pred21 en (S i) (n i)) :
    Pred21 en (aux3 S) fun e => ∏ i, n i e := by
  have h1 : ExistsImpEqGtDef (aux3 fun i => falseEqTrue2 en fun e => Fin (n i e)) (falseEqTrue2 en fun e => ∀ i, Fin (n i e)) :=
    ExistsImpEqGtDef.sub' (fun _ z e i => z i e) fun z => by
      simp only [aux3, falseEqTrue2, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((ExistsImpEqGtDef.aux3 h).trans h1).trans (existsImp_falseEq2 (by simp))

end CoreLib
