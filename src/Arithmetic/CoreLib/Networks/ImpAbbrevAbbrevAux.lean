module

public import Arithmetic.CoreLib.Networks.ElimPosElimEqGt
public import Arithmetic.CoreLib.Networks.Loc2

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : FintypeDecidableEqFintypeDecidableEqFintype B) : Type := D.A ⊕ D.J ⊕ D.J

def fn180 (D : FintypeDecidableEqFintypeDecidableEqFintype B) : Q D → B := Sum.elim D.node (Sum.elim D.nodeDefEq D.nodeDefEq)

def elimEqGtSomeEq (D : FintypeDecidableEqFintypeDecidableEqFintype B) : Q D → Option D.C := Sum.elim D.impOption (Sum.elim (fun j => some (D.imp5 j)) fun _ => none)

variable {D : FintypeDecidableEqFintypeDecidableEqFintype B}

def ExistsMemElimEq (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, elimEqGtSomeEq D q = some i

def Pred57 (H : Finset D.C) (q : Q D) : Prop := ExistsMemElimEq H q ∨ (q.isLeft ∧ D.pt (fn180 D q) = true)

theorem not_existsMem_empty (q : Q D) : ¬ExistsMemElimEq ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem existsMem_insert_iff_elimEq {H : Finset D.C} {i : D.C} {q : Q D} :
    ExistsMemElimEq (insert i H) q ↔ elimEqGtSomeEq D q = some i ∨ ExistsMemElimEq H q := by simp [ExistsMemElimEq]

theorem existsMem_iff_elimEq_eq {i : D.C} {q : Q D} : ExistsMemElimEq {i} q ↔ elimEqGtSomeEq D q = some i := by simp [ExistsMemElimEq]

theorem not_existsMem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : elimEqGtSomeEq D q = some i) :
    ¬ExistsMemElimEq H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.And3 ε γ₀)
include hD

omit [Fintype B] in
theorem nodeDef_eq_imp (j : D.J) : D.nodeDefEq j = D.imp3 (D.imp5 j) := hD.impOptionEqSomeImpNode _ _ (hD.impOptionEqSome j)

omit [Fintype B] in
theorem eq_imp {i : D.C} : ∀ {q : Q D}, elimEqGtSomeEq D q = some i → fn180 D q = D.imp3 i
  | .inl a, h => hD.impOptionEqSomeImpNode a i h
  | .inr (.inl j), h => (nodeDef_eq_imp hD j).trans (congrArg D.imp3 (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem not_pred {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : elimEqGtSomeEq D q = some i) :
    ¬Pred57 H q := by
  rintro (h | ⟨-, h⟩)
  · exact not_existsMem hi hq h
  · rw [eq_imp hD hq, hD.impEqFalse] at h
    exact Bool.false_ne_true h

end good

variable (t : Imp5 D Z W)

abbrev ImpAbbrevAbbrevAux : Type := (B → t.fn297) × (D.J → t.field97)
abbrev AbbrevAuxEq : Type := t.fn297 × t.field97
abbrev Aux : Type := ∀ j, t.Dc j

def aux15 : Q D → ImpAbbrevAbbrevAux t → AbbrevAuxEq t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.nodeDefEq j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → AbbrevAuxEq t → Aux t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def eq22 (a : Prop) (q : Q D) (k x : AbbrevAuxEq t) (o : Aux t) : ℚ := if a then post t q k o else indic (x = k)

theorem eq_post {a : Prop} (h : a) (q : Q D) (k x : AbbrevAuxEq t) (o : Aux t) : eq22 t a q k x o = post t q k o :=
  ite_eq_left h

theorem eq_indic_eq2 {a : Prop} (h : ¬a) (q : Q D) (k x : AbbrevAuxEq t) (o : Aux t) : eq22 t a q k x o = indic (x = k) :=
  ite_eq_right h

def fn142 (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → AbbrevAuxEq t) (o : Aux t) : ℚ :=
  eq22 t a q (k ι₀) (x ι₀) o * indic (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem eq_indic_eq {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → AbbrevAuxEq t) (o : Aux t) :
    fn142 t a q ι₀ k x o = indic (x = k) := by
  rw [fn142, eq_indic_eq2 t h, ← indic_and_eq_indic_mul_indic]
  refine indic_eq_indic ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def elimEqGt20 (V : Type) (H : Finset D.C) : V ⊕ Q D → ImpAbbrevAbbrevAux t → AbbrevAuxEq t × Aux t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => eq22 t (ExistsMemElimEq H q) q (aux15 t q e) x.1 x.2

def fn22 [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → AbbrevAuxEq t × Aux t) → ℚ :=
  Pred56 (fun _ => 1) (elimEqGt20 t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def fn16 (e : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t)) : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.nodeDefEq j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.nodeDefEq j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem eq177 (e : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t)) : fn16 t c (fn16 t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [fn16, h]
  · cases h : c (D.nodeDefEq j) <;> simp [fn16, h]
  · by_cases h : c b = some ι <;> simp [fn16, h]
  · by_cases h : c (D.nodeDefEq j) = some ι <;> simp [fn16, h]

theorem aux_one_eq_elim (e : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t)) (q : Q D) :
    aux15 t q (fn16 t c e).1 = (c (fn180 D q)).elim (aux15 t q e.1) fun ι => aux15 t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [aux15, fn16, fn180, h]
  · cases h : c (D.nodeDefEq j) <;> simp [aux15, fn16, fn180, h]
  · cases h : c (D.nodeDefEq j) <;> simp [aux15, fn16, fn180, h]

theorem aux_eq_some_aux (e : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t)) (q : Q D) (ι : Z₀) :
    aux15 t q ((fn16 t c e).2 ι) = if c (fn180 D q) = some ι then aux15 t q e.1 else aux15 t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [aux15, fn16, fn180, h]
  · by_cases h : c (D.nodeDefEq j) = some ι <;> simp [aux15, fn16, fn180, h]
  · by_cases h : c (D.nodeDefEq j) = some ι <;> simp [aux15, fn16, fn180, h]

theorem eq_gt_aux_eq_update_eq_gt (e : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t)) (q : Q D) {ι : Z₀} (h : c (fn180 D q) = some ι) :
    (fun ι' => aux15 t q ((fn16 t c e).2 ι')) =
      Function.update (fun ι' => aux15 t q (e.2 ι')) ι (aux15 t q e.1) := by
  funext ι'
  rw [aux_eq_some_aux, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem eq_gt_aux_eq (e : ImpAbbrevAbbrevAux t × (Z₀ → ImpAbbrevAbbrevAux t)) (q : Q D) (h : c (fn180 D q) = none) :
    (fun ι' => aux15 t q ((fn16 t c e).2 ι')) = fun ι' => aux15 t q (e.2 ι') := by
  funext ι'
  rw [aux_eq_some_aux, h, ite_eq_right (by simp)]

def eqOneInvFun2 {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → ImpAbbrevAbbrevAux t)) × ImpAbbrevAbbrevAux t ≃ ImpAbbrevAbbrevAux t × G × (Z₀ → ImpAbbrevAbbrevAux t) where
  toFun h := ((fn16 t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (fn16 t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (fn16 t (c h.2.1) (h.1, h.2.2)).2), (fn16 t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, eq177]
  right_inv h := by simp only [Prod.mk.eta, eq177]

theorem indic_update_eq_indic (x k : Z₀ → AbbrevAuxEq t) (ι : Z₀) (y : AbbrevAuxEq t) :
    indic (Function.update x ι y = k) = indic (y = k ι) * indic (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← indic_and_eq_indic_mul_indic, Function.update_eq_iff]

theorem indic_ne_imp_update (x k : Z₀ → AbbrevAuxEq t) (ι : Z₀) (y l : AbbrevAuxEq t) :
    indic (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      indic (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  indic_eq_indic (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem indic_update_eq_update (x k : Z₀ → AbbrevAuxEq t) (ι : Z₀) (y l : AbbrevAuxEq t) :
    indic (Function.update x ι y = Function.update k ι l) = indic (y = l) * indic (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [indic_update_eq_indic, Function.update_self]
  exact congrArg _ (indic_eq_indic (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem indic_eq_mul_update (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → AbbrevAuxEq t) (y l : AbbrevAuxEq t) (o : Aux t) :
    indic (x ι = k ι) * fn142 t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      fn142 t a q ι₀ k x o * indic (y = l) := by
  rw [fn142, fn142, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← indic_and_eq_indic_mul_indic,
    ← indic_and_eq_indic_mul_indic]
  congr 1
  refine indic_eq_indic ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev ImpImp : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → ImpAbbrevAbbrevAux t)

variable (Z₀ W₀) in
abbrev Omega : Type := (Z₀ × W₀) × (Z₀ → AbbrevAuxEq t) × Aux t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → AbbrevAuxEq t) (x : Omega Z₀ W₀ t) : ℚ :=
  indic (q.isLeft → x.1.2 = w) * indic (hz → x.1.1 = ι₀) * fn142 t a q ι₀ k x.2.1 x.2.2

def absInlEqGtIndic (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, ImpImp Z₀ W₀ X X₀ t → fn206 (fun v => X v × X₀ v) (fun _ : Q D => Omega Z₀ W₀ t) p → ℚ
  | .inl v, h, x => indic (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (fn180 D q)) (fun ι => aux15 t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def eqGtEqGtVariable (T : fn2 B Z W V X) (l : B → t.fn297) : (∀ v, X v) → ℚ :=
  T.fn39 (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : fn2 B Z W V X) (T₀ : fn2 B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : ImpImp Z₀ W₀ X X₀ t) : ℚ :=
  indic (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    eqGtEqGtVariable t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def predAbsInlPred (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, fn206 (fun v => X v × X₀ v) (fun _ : Q D => Omega Z₀ W₀ t) p) → ℚ :=
  Pred56 (wt t T T₀ s) (absInlEqGtIndic t (Pred57 H) (ExistsMemElimEq H) fun q z => z (fn180 D q))

end CoreLib.Networks.NSAux2
