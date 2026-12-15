module

public import Arithmetic.CoreLib.Networks.EqGtSSupPushEq
public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange
import Arithmetic.CoreLib.Networks.Lemmas4
import Arithmetic.CoreLib.Networks.DefSumAddElimAbbrevSub

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)
open NSEq12
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq127 {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D fn94 ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases fn94 : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using fn94), h v fn94]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using fn94)]

theorem defSum_add_halfPerimeter_insert (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → Plane) (q : V) :
    F.val (defSumLogStruct T y) + ((halfPerimeter fun v : (insert q S : Finset V) => y v) - halfPerimeter fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (defSumLogStruct (memOneEq2 {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if fn94 : v ∈ S then ⟨v, fn94⟩ else ⟨u, hu⟩
  have hh : ∀ v (fn94 : v ∈ S), h v = ⟨v, fn94⟩ := fun v fn94 => dite_eq_left fn94
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : Eq10 G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := defSum_add_elimAbbrev_sub F (push_ne_zero h0 h) hG (fun v => y v) (y q)
  have before : F.val (defSumLogStruct T y) ≤ F.val (defSumLogStruct (push h T) fun v : S => y v) := by
    refine F.defSum_le_defSum_comp (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine eq127 hS fun v fn94 => ?_
    rw [hh v fn94]
    exact (Function.update_self ..).symm
  have after : F.val (defSumLogStruct (someOneEq (push h T) ⟨u, hu⟩ c') (elimAbbrevDefOne (y q) fun v : S => y v)) ≤
      F.val (defSumLogStruct (memOneEq2 {u} q c T) y) := by
    have hy : (elimAbbrevDefOne (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.eq52 (ExistsImpEq.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, someOneEq, memOneEq2, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (eq127 hS fun v fn94 => by rw [hh v fn94]) rfl
  have hg : F.g (elimAbbrevDefOne (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.eq265 (by ext b; simp [Option.exists])
  rw [← F.eq_halfPerimeter, ← F.eq_halfPerimeter, ← hg]
  linarith

end CoreLib.Networks
