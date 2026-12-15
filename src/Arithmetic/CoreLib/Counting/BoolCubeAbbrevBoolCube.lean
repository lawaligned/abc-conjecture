module

public import Arithmetic.CoreLib.Counting.FintypeCardLePowImp

@[expose] public section

namespace CoreLib.Counting.NSEqGtElim3
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

structure Struct20 (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_struct5 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (Struct20 T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev boolCubeAbbrevBoolCube (T η : ℕ) := BoolCube T × BoolCube η
abbrev boolCubeDefEqEq (T η : ℕ) := BoolCube T × F × BoolCube η
def eqEq10 {η : ℕ} (n : F × BoolCube η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma injective_eqEq_eq {η : ℕ} : Function.Injective (eqEq10 (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma add_eq22 {T : ℕ} (a b : BoolCube T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace Struct20
variable {T η : ℕ} {finAbbrevEq : Type} (G : Struct20 T η)

def fn210 (s : Bool) (d : BoolCube η) : BoolCube T := fun t => if G.H t = s then d (G.φ t) else 0
def eq7 (s : Bool) (g : BoolCube T) : BoolCube η := eqEq9 (G.H · = s) G.φ g
def one10 (s : Bool) (m : boolCubeAbbrevBoolCube T η → BoolCube η) (i : boolCubeAbbrevBoolCube T η) : BoolCube η := m i + G.eq7 s i.1
def mid (m : boolCubeAbbrevBoolCube T η → BoolCube η) (i : boolCubeAbbrevBoolCube T η) : BoolCube T := i.1 + G.fn210 false (G.one10 false m i)
def fn245 (m : Bool → boolCubeAbbrevBoolCube T η → BoolCube η) (s : Bool) (i : boolCubeAbbrevBoolCube T η) : BoolCube T := cond s (G.mid (m false) i) i.1
def addOneDefImpBool (m : Bool → boolCubeAbbrevBoolCube T η → BoolCube η) (s : Bool) (i : boolCubeAbbrevBoolCube T η) : BoolCube T := G.fn245 m s i + G.fn210 s (G.one10 s (m s) i)
def eq22 (c : boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F) (m : Bool → boolCubeAbbrevBoolCube T η → BoolCube η) (s : Bool) (i : boolCubeAbbrevBoolCube T η) : boolCubeDefEqEq T η :=
  (G.fn245 m s i, inlFalseDef c i, G.one10 s (m s) i)
def eqGt22 (c : boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F) (m : Bool → boolCubeAbbrevBoolCube T η → BoolCube η) (s : Bool) : boolCubeDefEqEq T η → Option (Bool × Fin η) → F :=
  eqEq9 (SysAction c) (G.eq22 c m s) fun i =>
    elimOneDef (condOneLemma (cond s (G.one10 false (m false) i) i.2) (lead c (G.one10 true (m true)) i))
def addVariableImp {V : Type} (s : Bool) (u : boolCubeDefEqEq T η → V) (g : BoolCube T) (n : F × BoolCube η) : V := u (g + G.fn210 s n.2, n)

variable {G} {c : boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F} {m : Bool → boolCubeAbbrevBoolCube T η → BoolCube η}

lemma eq589 {s : Bool} {t : Fin T} (h : G.H t = s) (g : BoolCube T) : G.eq7 s g (G.φ t) = g t :=
  eqEq_eq12 (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma eq593 {s : Bool} {g g' : BoolCube T} (h : ∀ t, G.H t = s → g t = g' t) : G.eq7 s g = G.eq7 s g' := by
  funext r
  unfold eq7 eqEq9
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma mid_eq_false_one (m : boolCubeAbbrevBoolCube T η → BoolCube η) (i : boolCubeAbbrevBoolCube T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, fn210, one10, Pi.add_apply]
  split_ifs with h
  · rw [eq589 h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma addOne_true_eq (i : boolCubeAbbrevBoolCube T η) (t : Fin T) : G.addOneDefImpBool m true i t = m (G.H t) i (G.φ t) := by
  simp only [addOneDefImpBool, fn245, Bool.cond_true, Pi.add_apply, mid_eq_false_one, fn210, one10]
  cases h : G.H t
  · simp
  · simp [eq589 h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma addVariable_addOne_inlFalse_one {V : Type} (s : Bool) (u : boolCubeDefEqEq T η → V) (i : boolCubeAbbrevBoolCube T η) :
    G.addVariableImp s u (G.addOneDefImpBool m s i) (inlFalseDef c i, G.one10 s (m s) i) = u (G.eq22 c m s i) := by
  rw [addVariableImp, addOneDefImpBool, add_eq22, eq22]
lemma eq_add_iff_addOne (s : Bool) (i : boolCubeAbbrevBoolCube T η) (g : BoolCube T) (n : F × BoolCube η) : G.eq22 c m s i = (g + G.fn210 s n.2, n) ↔
    G.addOneDefImpBool m s i = g ∧ (inlFalseDef c i, G.one10 s (m s) i) = n := by
  rw [eq22, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [addOneDefImpBool, e, add_eq22], by rintro rfl; rw [addOneDefImpBool, add_eq22]⟩

lemma struct_mid_one_false {m : boolCubeAbbrevBoolCube T η → BoolCube η} (h : Struct22 c Prod.fst m) : Struct22 c (G.mid m) (G.one10 false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [one10, one10, e, add_left_inj] at d
  exact h i j a b e r d

structure IsValid (G : Struct20 T η) (c : boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F) (m : Bool → boolCubeAbbrevBoolCube T η → BoolCube η) : Prop where
  eq14 : ∀ s i, SysAction c i → m s (defImp c i) = m s i
  names : ∀ s, Struct22 c (G.fn245 m s) (m s)

lemma IsValid.aux518 (h : G.IsValid c m) (s : Bool) (i j : boolCubeAbbrevBoolCube T η) (a : SysAction c i) (b : SysAction c j)
    (e : G.eq22 c m s i = G.eq22 c m s j) : i = j := by
  simp only [eq22, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.eq7 s i.1 = G.eq7 s j.1 := eq593 fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [fn245, mid_eq_false_one, ht] using this
  simpa only [one10, this, add_left_inj] using e.2.2

lemma eq_defImp2 {V : Type} [Zero V] (h : one8 c) (ok : G.IsValid c m) (v : boolCubeAbbrevBoolCube T η → V) (u : Bool → boolCubeDefEqEq T η → V) :
    ((∀ s p, G.eqGt22 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, ImpExistsAnd (fun n => Sum.elim (fun n : F × BoolCube η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.eqGt22 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim eqEq10 fun n => eqEq10 (0, fun t => G.eqGt22 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, ImpExistsAnd (fun n => Sum.elim (fun n => G.addVariableImp false (G.eqGt22 c m false) g n none)
          (fun n => G.eqGt22 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim eqEq10 fun n => eqEq10 (n.1, fun t => G.eqGt22 c m true (g, n) (some (false, t))))
        (Sum.elim (G.addVariableImp false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, ImpExistsAnd (fun n : (F × BoolCube η) ⊕ F × BoolCube η =>
          Sum.elim (fun _ => 0) (fun n => G.addVariableImp true (G.eqGt22 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim eqEq10 fun n => eqEq10 (0, fun t => G.addVariableImp true (G.eqGt22 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.addVariableImp true (u true) g))) ↔
    (∀ s, u s = eqEq9 (SysAction c) (G.eq22 c m s) v) ∧ ∀ i, SysAction c i → v i = v (defImp c i) := by
  have fl : ∀ s p, G.eqGt22 c m s p none = 1 ↔ ∃ i, SysAction c i ∧ G.eq22 c m s i = p :=
    fun s => eqEq_eq_one_iff (r := none) fun _ => rfl
  have fr : ∀ s g n, G.addVariableImp s (G.eqGt22 c m s) g n none = 1 ↔
      ∃ i, SysAction c i ∧ G.addOneDefImpBool m s i = g ∧ (inlFalseDef c i, G.one10 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [eq_add_iff_addOne])
  have fs : ∀ s g n, G.eqGt22 c m s (g, n) none = 1 ↔ ∃ i, SysAction c i ∧ G.fn245 m s i = g ∧ (inlFalseDef c i, G.one10 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [eq22, Prod.mk.injEq])
  have defSumLogStruct : ∀ s i, SysAction c i → G.eqGt22 c m s (G.eq22 c m s i) = _ := fun s i a => eqEq_eq12 (ok.aux518 s) a
  have nm : ∀ s i j, SysAction c i → SysAction c j → G.addOneDefImpBool m s i = G.addOneDefImpBool m s j →
      (inlFalseDef c i, G.one10 s (m s) i) = (inlFalseDef c j, G.one10 s (m s) j) → i = j := fun s i j a b e e' =>
    ok.aux518 s i j a b (((eq_add_iff_addOne s i _ _).2 ⟨e, e'⟩).trans ((eq_add_iff_addOne s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [inlFalse_eq_defImp_inlFalse h (G.addOneDefImpBool m true) (G.one10 true (m true)) (fun i => eqEq10 (0, G.one10 true (m true) i)) (fr true),
    eq_of_impExists_eq (ac := SysAction c) (G.addOneDefImpBool m false) (fun i => (inlFalseDef c i, G.one10 false (m false) i))
      (fun i => (inlFalseDef c i, G.one10 true (m true) i)) (fr false) (fs true),
    eq_of_impExists_eq (ac := SysAction c) Prod.fst (fun i => (0, i.2)) (fun i => (inlFalseDef c i, G.one10 false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, addVariable_addOne_inlFalse_one, eq_zero_of_eq_eqEq (ok.aux518 _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, x2⟩
      have k : ∀ i, SysAction c i → u true (G.eq22 c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((x2 i a).trans (k _ (sysAction_defImp h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (sysAction_defImp h a)).symm)⟩
  · exact fun i a => congrArg (fun w => eqEq10 (0, w)) (funext fun t => congrFun (defSumLogStruct false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (injective_eqEq_eq e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => eqEq10 (inlFalseDef c i, w)) (funext fun t => congrFun (defSumLogStruct true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (injective_eqEq_eq e')
  · exact fun i a => funext fun t => by rw [addOne_true_eq, addOne_true_eq, ok.eq14 _ i a]
  · intro i a
    rw [addVariable_addOne_inlFalse_one, defSumLogStruct true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (injective_eqEq_eq d)).2)

end Struct20

end
end CoreLib.Counting.NSEqGtElim3
