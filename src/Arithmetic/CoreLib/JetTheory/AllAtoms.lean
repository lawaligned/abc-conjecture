module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.JetTheory

inductive Term (α : Type)
  | atom (a : α)
  | sup (x y : Term α)
  | inf (x y : Term α)

namespace Term
variable {α β γ : Type}
instance : Max (Term α) := ⟨sup⟩
instance : Min (Term α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : Term α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def aux35 (f : α → Term β) : Term α → Term β
  | atom a => f a
  | sup x y => sup (x.aux35 f) (y.aux35 f)
  | inf x y => inf (x.aux35 f) (y.aux35 f)
def map (f : α → β) (x : Term α) : Term β := x.aux35 fun a => atom (f a)
def AllAtoms (q : α → Prop) : Term α → Prop
  | atom a => q a
  | sup x y => x.AllAtoms q ∧ y.AllAtoms q
  | inf x y => x.AllAtoms q ∧ y.AllAtoms q
def foldrSupDef (x₀ : Term α) (l : List (Term α)) : Term α := l.foldr sup x₀
def foldrInfSection (x₀ : Term α) (l : List (Term α)) : Term α := l.foldr inf x₀

section Sec
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem atom_eval_eq (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_eq_eval3 (x y : Term α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_eq_eval (x y : Term α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem atom_allAtoms_iff (q : α → Prop) (a : α) : (atom a).AllAtoms q ↔ q a := Iff.rfl
@[simp] theorem atom_aux_eq (g : α → Term β) (a : α) : (atom a).aux35 g = g a := rfl
@[simp] theorem aux_eq_aux9 (g : α → Term β) (x y : Term α) : (x ⊔ y).aux35 g = x.aux35 g ⊔ y.aux35 g := rfl
@[simp] theorem aux_eq_aux4 (g : α → Term β) (x y : Term α) : (x ⊓ y).aux35 g = x.aux35 g ⊓ y.aux35 g := rfl
theorem aux_eval_eq_eval (h : β → L) (g : α → Term β) (x : Term α) : (x.aux35 g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem map_eval_eq_eval_map (h : β → L) (g : α → β) (x : Term α) : (x.map g).eval h = x.eval (h ∘ g) := aux_eval_eq_eval h _ x
theorem aux_eq_aux_eq (g : α → Term β) (h : β → Term γ) (x : Term α) : (x.aux35 g).aux35 h = x.aux35 fun a => (g a).aux35 h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem AllAtoms.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : Term α} (hx : x.AllAtoms q) : x.AllAtoms q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem AllAtoms.aux35 {q : α → Prop} {q' : β → Prop} {g : α → Term β} (h : ∀ a, q a → (g a).AllAtoms q') {x : Term α}
    (hx : x.AllAtoms q) : (x.aux35 g).AllAtoms q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem AllAtoms.eval_mem_eval {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : Term α}
    (hx : x.AllAtoms fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem foldrSup_allAtoms_allAtoms_allAtoms (q : α → Prop) (x₀ : Term α) (l : List (Term α)) : (foldrSupDef x₀ l).AllAtoms q ↔ x₀.AllAtoms q ∧ ∀ x ∈ l, x.AllAtoms q := by
  induction l with
  | nil => simp [foldrSupDef]
  | cons y l ih => simp only [foldrSupDef, List.foldr_cons, AllAtoms, List.forall_mem_cons] at ih ⊢; tauto
theorem foldrInf_allAtoms_iff_allAtoms (q : α → Prop) (x₀ : Term α) (l : List (Term α)) : (foldrInfSection x₀ l).AllAtoms q ↔ x₀.AllAtoms q ∧ ∀ x ∈ l, x.AllAtoms q := by
  induction l with
  | nil => simp [foldrInfSection]
  | cons y l ih => simp only [foldrInfSection, List.foldr_cons, AllAtoms, List.forall_mem_cons] at ih ⊢; tauto
theorem foldrSup_eval_le_iff {x₀ : Term α} {l : List (Term α)} {b : L} :
    (foldrSupDef x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [foldrSupDef]
  | cons y l ih => simp only [foldrSupDef, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem le_foldrInf_eval_iff {x₀ : Term α} {l : List (Term α)} {b : L} :
    b ≤ (foldrInfSection x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [foldrInfSection]
  | cons y l ih => simp only [foldrInfSection, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem foldrSup_aux_eq_foldrSup (g : α → Term β) (x₀ : Term α) (l : List (Term α)) :
    (foldrSupDef x₀ l).aux35 g = foldrSupDef (x₀.aux35 g) (l.map (aux35 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem foldrInf_aux_eq_foldrInf (g : α → Term β) (x₀ : Term α) (l : List (Term α)) :
    (foldrInfSection x₀ l).aux35 g = foldrInfSection (x₀.aux35 g) (l.map (aux35 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end Sec
end Term

abbrev WittPt (A : Type) := Fin 7 → A
abbrev Struct4 (n : ℕ) := Option (Fin 6 × Fin n)
def Struct4.eq38 {n : ℕ} : Struct4 n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def Struct4.eq40 {n : ℕ} : Struct4 n → ℕ
  | none => 0
  | some q => q.2
abbrev bool (n : ℕ) := Struct4 n × Bool
abbrev GroupRing (n : ℕ) := bool n × Fin n → ℝ≥0

def absEqGt {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : WittPt A) (E : bool n → M) : bool n → M
  | (β, false) => E (β, false) + y β.eq38 • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : Struct4 n → ℝ≥0) : GroupRing n := fun q =>
  if (q.2 : ℕ) = q.1.1.eq40 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def o097893 (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : Struct4 n => β.eq38 ∈ T).card

structure StructImpGeZero (V : Type) (n : ℕ) where
  y : V
  s : Struct4 n → ℝ≥0
  t : Struct4 n → ℝ≥0
  β : ℝ
def StructImpGeZero.map {V V' : Type} {n : ℕ} (f : V → V') (x : StructImpGeZero V n) : StructImpGeZero V' n := ⟨f x.y, x.s, x.t, x.β⟩
def StructImpGeZero.Pred63 {V : Type} {n : ℕ} (x : StructImpGeZero V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def absEqStepMul {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} (ζ : NSAbsFinEq.Struct71 W n)
    (E : bool n → NSAbsFinEq.Omega → ZMod (p ^ n)) (σ : ℝ) (x : StructImpGeZero (WittPt (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (absEqGt x.y E) (wt x.s x.t)).step (x.β * σ)

inductive Constraint (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def Constraint.map {V V' : Type} (f : V → V') : Constraint V → Constraint V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def Constraint.IsValid {V : Type} : Constraint V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure ZeroZero2 where
  A : ℝ
  ε : ℝ
  zeroLt8 : 0 < A
  ε_pos : 0 < ε

namespace ZeroZero2
variable (s : ZeroZero2) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem zero_lt20 : 0 < s.N := div_pos s.ε_pos s.zeroLt8
def fn269 (β : Struct4 n) (α : ℝ) : StructImpGeZero V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def zero3 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : StructImpGeZero V n := ⟨0, 0, fun β => ω β.eq38, γ * s.N⟩
def imp2 (z : V) (T : Finset (Fin 7)) (θ : ℝ) : StructImpGeZero V n :=
  ⟨z, fun β => if β.eq38 ∈ T then 1 else 0, 0, o097893 n T * s.A - θ * s.N⟩
def M : Term (StructImpGeZero V n) :=
  .foldrInfSection (.atom (fn269 n none s.A)) ((Finset.univ : Finset (Struct4 n)).toList.map fun β =>
    .atom (fn269 n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def Alg : Term (StructImpGeZero V n) :=
  s.M n ⊓ .foldrSupDef (.atom (s.zero3 n 1 1)) ((Finset.univ : Finset (Struct4 n)).toList.map fun β =>
    .atom (fn269 n β (s.A + s.ε * s.N)))
def S : Constraint V → Term (StructImpGeZero V n)
  | .t z T θ => (s.M n ⊓ .atom (s.imp2 n z T θ)) ⊔ s.Alg n
  | .c ω γ => (s.M n ⊓ .atom (s.zero3 n ω γ)) ⊔ s.Alg n
end ZeroZero2

end CoreLib.JetTheory
