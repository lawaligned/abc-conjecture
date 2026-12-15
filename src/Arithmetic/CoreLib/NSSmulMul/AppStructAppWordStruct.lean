module

public import Arithmetic.CoreLib.NSSmulMul.AuxOneMatrixEq

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSSmulMul
open GlobalSystem

structure Struct25 (A : GlobalSystem) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.Struct70 S
attribute [instance] Struct25.fin

variable {A : GlobalSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : GlobalSystem) : Setoid (Struct25 A) where
  r x y := ∃ e : x.ι ≃ y.ι, aux21 e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, aux_refl_eq _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, aux_trans_eq_aux, e.self_trans_symm, aux_refl_eq]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← aux_trans_eq_aux, h, h']⟩ }

def Eq2 (A : GlobalSystem) : Type 1 := Quotient (inferInstance : Setoid (Struct25 A))

def eqEq6 (S : A.M.Sub ι) (h : A.Struct70 S) : Eq2 A := Quotient.mk _ ⟨ι, S, h⟩

theorem eqEq_eq_eqEq_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : eqEq6 S h = eqEq6 S' h' ↔ ∃ e : ι ≃ κ, aux21 e S = S' :=
  Quotient.eq

theorem eqEq_aux_eq_eqEq (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.Struct70 S) (h') : eqEq6 (aux21 e S) h' = eqEq6 S h :=
  (eqEq_eq_eqEq_iff.2 ⟨e, rfl⟩).symm

theorem eq405 {S S' : A.M.Sub ι} (e : S = S') (h h') : eqEq6 S h = eqEq6 S' h' := by subst e; rfl

@[elab_as_elim]
theorem Eq2.indic {P : Eq2 A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.Struct70 S), P (eqEq6 S h))
    (a : Eq2 A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem aux_word_struct_aux ⦃x x' : Struct25 A⦄ (h : x ≈ x') ⦃y y' : Struct25 A⦄ (h' : y ≈ y') :
    (⟨_, aux51 x.S y.S, struct_aux2 x.word y.word⟩ : Struct25 A) ≈ ⟨_, aux51 x'.S y'.S, struct_aux2 x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [aux_sumCongr_aux_eq_aux, h, h']⟩

instance : Add (Eq2 A) := ⟨Quotient.map₂ (fun x y => ⟨_, aux51 x.S y.S, struct_aux2 x.word y.word⟩) aux_word_struct_aux⟩
instance : Zero (Eq2 A) := ⟨eqEq6 (⊥ : A.M.Sub Empty) struct_bot_sub2⟩

theorem eqEq_aux_eq_eqEq_add_eqEq {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Struct70 S) (h' : A.Struct70 S') (h'') :
    eqEq6 (aux51 S S') h'' = eqEq6 S h + eqEq6 S' h' := rfl

theorem Eq2.add_eq_add13 (a b : Eq2 A) : a + b = b + a := by
  induction a using Eq2.indic
  induction b using Eq2.indic
  exact eqEq_eq_eqEq_iff.2 ⟨_, aux_sumComm_aux_eq _ _⟩

theorem Eq2.add_eq_add12 (a b c : Eq2 A) : a + b + c = a + (b + c) := by
  induction a using Eq2.indic
  induction b using Eq2.indic
  induction c using Eq2.indic
  exact eqEq_eq_eqEq_iff.2 ⟨_, aux_sumAssoc_aux_eq _ _ _⟩

theorem eqEq_add_eq [IsEmpty ι] {S : A.M.Sub ι} (h : A.Struct70 S) (a : Eq2 A) : eqEq6 S h + a = a := by
  induction a using Eq2.indic
  exact eqEq_eq_eqEq_iff.2 ⟨_, aux_emptySum_aux_eq _ _⟩

instance : AddCommMonoid (Eq2 A) where
  add_assoc := Eq2.add_eq_add12
  add_comm := Eq2.add_eq_add13
  zero_add := eqEq_add_eq _
  add_zero a := (Eq2.add_eq_add13 a 0).trans (eqEq_add_eq _ a)
  nsmul := nsmulRec

theorem eqEq_eq_zero4 [IsEmpty ι] {S : A.M.Sub ι} (h : A.Struct70 S) : eqEq6 S h = 0 :=
  (add_zero _).symm.trans (eqEq_add_eq h 0)

theorem app_structApp_word_struct (g : RenamingGroup CoordIdx) ⦃x y : Struct25 A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, struct_app g x.word⟩ : Struct25 A) ≈ ⟨_, (A.act.hom g).app _ y.S, struct_app g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).fintypeMatrix2 _ _).symm.trans (congrArg _ h)⟩

instance : SMul (RenamingGroup CoordIdx) (Eq2 A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, struct_app g x.word⟩) (app_structApp_word_struct g)⟩

theorem smul_eqEq_eq_eqEq (g : RenamingGroup CoordIdx) {S : A.M.Sub ι} (h : A.Struct70 S) :
    g • eqEq6 S h = eqEq6 ((A.act.hom g).app ι S) (struct_app g h) := rfl

instance : MulAction (RenamingGroup CoordIdx) (Eq2 A) where
  one_smul a := by
    induction a using Eq2.indic
    exact eq405 (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using Eq2.indic
    exact eq405 (A.act.mul g h _ _) _ _

theorem Eq2.smul_add_eq_smul_add_smul (g : RenamingGroup CoordIdx) (a b : Eq2 A) : g • (a + b) = g • a + g • b := by
  induction a using Eq2.indic
  induction b using Eq2.indic
  exact eq405 (app_aux_eq_aux _ _ _) _ _

end CoreLib.NSSmulMul
