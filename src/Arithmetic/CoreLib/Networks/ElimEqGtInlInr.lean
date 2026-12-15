module

public import Arithmetic.CoreLib.Networks.DefSumSumImpNodeElim

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSDivEqNone
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem le65 (ψ : ImpFintypeDecidableEq P B G) {S : fn2 B Z' W' V X'} {T : fn2 B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : fn2 B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.ExistsImpEq U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [eq_gt_eq_zero (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have p3 : U.Pred28 T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun h6 => hz (funext fun b => ?_)
      rw [← h6 b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y p3 hU)

variable (D : FintypeDecidableEqFintypeDecidableEqFintype B)

abbrev DivEqNone : Type := {a : D.A // D.impOption a = none} ⊕ D.J

def elimEqGtNodeAbbrev : DivEqNone D → B := Sum.elim (fun a => D.node a) D.nodeDefEq

abbrev Struct39 (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def elimEqGtInlInr : DivEqNone D → Struct39 D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (fn297 field97 : Type) (Dc : D.J → Type)

@[reducible] def eqGtEqGtEq (X : V → Type) : Struct39 D V → Type :=
  fn206 (fn206 X (fn206 (fun _ => fn297) (fn206 Dc fun _ => field97))) fun j => fn297 × Dc j × field97

def eqNoneImp (T : fn2 B Z W V X) : fn2 B (Z × fn297) W (Struct39 D V) (eqGtEqGtEq D fn297 field97 Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.impOption a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.nodeDefEq j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def fn156 : D.J ⊕ D.J → Bool → Struct39 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def elimEqGtInlVariable : V ⊕ DivEqNone D → Struct39 D V := Sum.elim (fun v => .inl (.inl v)) (elimEqGtInlInr D)

variable [Fintype fn297] [Nonempty fn297] [Fintype field97] [Nonempty field97] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance fintypeEqGtFieldInst (p : Struct39 D V) : Fintype (eqGtEqGtEq D fn297 field97 Dc X p) :=
  inferInstanceAs (Fintype (fn206 (fn206 X (fn206 (fun _ => fn297) (fn206 Dc fun _ => field97))) (fun j => fn297 × Dc j × field97) p))

open Classical in
def memAndElimEqEq (T : fn2 B Z W V X) : fn2 B ((Z × fn297) × Unit) (W × Unit) (Struct39 D V) fun _ =>
    (∀ p, fn206 X (fun _ : DivEqNone D => fn297) p) × ∀ e, fn206 Dc (fun _ : D.J => field97) e :=
  ((T.memAndInr (elimEqGtNodeAbbrev D) fun _ => (univ : Finset fn297)).push (elimEqGtInlVariable D)).tensorProd
    (fn2.defTensorProdEq B (falseEqTrue2 (fn156 D) (fn206 Dc fun _ => field97)))

def aux40 : ∀ p : Struct39 D V, (∀ p, fn206 X (fun _ : DivEqNone D => fn297) p) × (∀ e, fn206 Dc (fun _ : D.J => field97) e) →
    eqGtEqGtEq D fn297 field97 Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.impOption a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary fn297
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem memAnd_field_eq_eqNone (T : fn2 B Z W V X) (z w x) : memAndElimEqEq D fn297 field97 Dc T z w x =
    eqNoneImp D fn297 field97 Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => aux40 D fn297 field97 Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.impOption a = none), aux40 D fn297 field97 Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (elimEqGtInlVariable D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [memAndElimEqEq, fn2.tensorProd, CoreLib.tensorProd, fn2.push, CoreLib.push, fn2.memAndInr, fn2.defTensorProdEq, falseEqTrue2, eqNoneImp, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem memAnd_eq_gt_univ {A : Type} {T : fn2 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.memAndInr node (fun _ => (univ : Finset fn297)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : fn297 := Classical.arbitrary fn297
  let x' : ∀ p, fn206 X (fun _ : A => fn297) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [fn2.memAndInr, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem push_ne_zero2 {V' : Type} [Fintype V'] [DecidableEq V'] {T : fn2 B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => push_ne_zero hw f (congrFun (congrFun h z) w)

theorem tensorProd_defTensor_ne_zero {T : fn2 B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.tensorProd (fn2.defTensorProdEq B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => tensorProd_ne_zero hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem nonempty_eq_gt_field : ∀ e, Nonempty (fn206 Dc (fun _ : D.J => field97) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty field97)

open Classical in
theorem falseEq_eq_gt_field : falseEqTrue2 (fn156 D (V := V)) (fn206 Dc fun _ => field97) ≠ 0 := fun h => by
  have := nonempty_eq_gt_field D field97 Dc
  simpa [falseEqTrue2] using congrFun h fun _ _ => Classical.arbitrary _

theorem memAnd_field_ne_zero {T : fn2 B Z W V X} (h0 : T ≠ 0) : memAndElimEqEq D fn297 field97 Dc T ≠ 0 := by
  classical
  exact tensorProd_defTensor_ne_zero (push_ne_zero2 (memAnd_eq_gt_univ fn297 h0 _) _) (falseEq_eq_gt_field D field97 Dc)

theorem eqNone_field_ne_zero {T : fn2 B Z W V X} (h0 : T ≠ 0) : eqNoneImp D fn297 field97 Dc T ≠ 0 := fun h =>
  memAnd_field_ne_zero D fn297 field97 Dc h0 (by
    funext z w x
    rw [memAnd_field_eq_eqNone, h]
    rfl)

theorem eq_gt_inl_add (hG : 0 < G) (ψ : ImpFintypeDecidableEq P B G) {F : ImpZeroImp P} (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) {T : fn2 B Z W V X}
    (h0 : T ≠ 0) (π : Struct39 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // elimEqGtNodeAbbrev D h = b} => π (elimEqGtInlInr D h)) * Real.log (Fintype.card fn297) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card field97)) ≤
      ψ.val (eqNoneImp D fn297 field97 Dc T) π := by
  classical
  have := nonempty_eq_gt_field D field97 Dc
  refine le_trans (le_of_eq ?_) (le65 ψ (Equiv.prodUnique _ Unit) Prod.fst (aux40 D fn297 field97 Dc)
    (memAnd_field_eq_eqNone D fn297 field97 Dc T) (memAnd_field_ne_zero D fn297 field97 Dc h0) π)
  have hw : fn2.defTensorProdEq B (falseEqTrue2 (fn156 D (V := V)) (fn206 Dc fun _ => field97)) ≠ 0 := fun h =>
    falseEq_eq_gt_field D field97 Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ elimEqGtInlVariable D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (elimEqGtInlInr D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (falseEqTrue2 (fn156 D (V := V)) (fn206 Dc fun _ => field97)) π
  rw [Function.id_comp, F.falseEqTrue2, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [memAndElimEqEq, ψ.mul π (push_ne_zero2 (memAnd_eq_gt_univ fn297 h0 _) _) hw, ψ.push _ _ (memAnd_eq_gt_univ fn297 h0 _), hπ,
    ψ.memAnd_elim_eq_add_sum_div_eq hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end CoreLib.Networks.NSDivEqNone
