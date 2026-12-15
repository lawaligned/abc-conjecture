module

public import Arithmetic.CoreLib.Networks.ElimAbbrevDefOne
import Arithmetic.CoreLib.Networks.CardMulAbsSmul

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEq12
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : ImpZeroImp P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem someOne_ne_zero (h0 : T ≠ 0) : someOneEq T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [someOneEq] using hx

theorem add_elimAbbrev_mul_log [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, someOneEq (fn79 (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (defSumLogStruct (someOneEq (fn79 (A j) T u c) u c) (elimAbbrevDefOne p y))) :
    s + F.g (elimAbbrevDefOne p y) * Real.log (Fintype.card J) ≤ F.val (defSumLogStruct (fn4 w T u c) (defOneOneImp p p y)) := by
  have chain := F.eq26 (X := fun _ => X × I) (fun j => someOneEq (fn79 (A j) T u c) u c) (elimAbbrevDefOne p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => elimAbbrevDefOne p y v) = F.g (elimAbbrevDefOne p y) :=
    F.eq265 (by ext b; simp)
  have hy : defOneOneImp p p y = elimAbbrevDefOne p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.defSum_le_defSum_comp (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ fn94 => by simp [fn94]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, fn4, someOneEq, fn79, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem someOne_ne_zero_and [Nonempty I] [MulAction.IsPretransitive G I] (hG : Eq10 G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    someOneEq (fn79 A T u c) u c ≠ 0 ∧ F.val (defSumLogStruct (someOneEq T u c) y') - F.g y' * Real.log R ≤
      F.val (defSumLogStruct (someOneEq (fn79 A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := aux125 G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := someOneEq (fn79 {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = someOneEq T u c := by
    ext z
    simp only [part, someOneEq, fn79, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, ExistsImpEq (part k) (someOneEq (fn79 A T u c) u c) := by
    intro k
    refine ExistsImpEq.aux36 (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ fn94 => by simp [fn94]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, someOneEq, fn79, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have x2 : ∑ k, part k ≠ 0 := hsum ▸ someOne_ne_zero u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero x2
  refine ⟨(hres k).ne_zero14 hk, ?_⟩
  have := F.sum_le7 part y' (fun k _ => F.eq52 (hres k) y') x2
  rw [hsum, Fintype.card_fin] at this
  linarith

end CoreLib.Networks.NSEq12
