module

public import Arithmetic.CoreLib.Networks.SSupEqGtEqGtOneEqSSup
import Arithmetic.CoreLib.Networks.SSupLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem sSup_le_sSup6 (φ : ImpFintypeImp V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.sSupAbsExistsImpZero S ws ≤ φ.sSupAbsExistsImpZero T wt := by
  have h : Pred19 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (Pred19.aux37 _ _).pullback f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.sSup_le3 h0 fun n τ hp => φ.add_le_mul_sSup2 (Pred19.eq7 (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.powerOf n

structure Struct28 (V : Type) : Type 1 where
  U : Type
  X : Type
  [arg76 : Fintype U]
  [arg35 : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] Struct28.arg76 Struct28.arg35

namespace Struct28
variable (N : Struct28 V)

def fn161 (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem eq243 (u : N.U) : N.fn161 (N.l u) = N.c u := by
  rw [fn161, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem eq203 {z : V → N.X} (h : N.fn161 z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, aux154 hu⟩

variable {N} in
theorem ne_zero47 (h : ∃ u, N.c u ≠ 0) : N.fn161 ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.eq243 u ▸ hu⟩

def val (φ : ImpFintypeImp V) (o : V) (w : N.X → ℝ) : ℝ := φ.sSupAbsExistsImpZero N.fn161 fun v a => if v = o then w a else 0

variable {N} {N' : Struct28 V} (φ : ImpFintypeImp V) (o : V)

private theorem sum_eq_zero_eq {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem le_add11 (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.sSup_le_sSup_add (ne_zero47 h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := eq203 hx
  rw [sum_eq_zero_eq, sum_eq_zero_eq]
  exact h u

theorem le28 (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have x3 (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have h6 (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (x3 x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, fn94⟩ := not_forall.1 (mt (x3 x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 fn94, Int.cast_zero])
  refine φ.sSup_le_sSup4 A (fun x => ?_) (ne_zero47 h0) fun x z hz hx => ?_
  · have h1 : fn15 (fun v a b => (A v a b : ℚ)) N.fn161 x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [fn15, fn161, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, fn161]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [h6, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [h6, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := eq203 hz
    obtain ⟨u', rfl, rfl⟩ := (x3 x u).1 hx
    rw [sum_eq_zero_eq, sum_eq_zero_eq]
    exact hw u'

theorem eq105 (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (le28 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (le28 φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem eq147 (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : Struct28 V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have h6 : N₀.fn161 = N.fn161 := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (eq105 (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.sSupAbsExistsImpZero · _) h6)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem injective_div_one_or : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

def cat : Struct28 V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.injective_div_one_or b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem eqGt_eq_gt_cat (p : (N.cat b ho m₀).U) :
    eqGtOneOne (fun _ => b) o S m₀ N.fn161 ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  change N.fn161 (N.l u) * (if b (N.l u o) then allEq S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [eq243]
  split_ifs with h1 h2
  · rw [allEq, ite_eq_left fun u hu v fn94 => by simp [hu, fn94], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem cat_eq_eqGt_eq (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).fn161 x = eqGtOneOne (fun _ => b) o S m₀ N.fn161 x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [eqGt_eq_gt_cat, eq243]
    rfl
  have h1 : (N.cat b ho m₀).fn161 x = 0 := by_contra fun h' => h (eq203 h')
  refine h1.trans (Eq.symm (by_contra fun x2 => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 x2
  obtain ⟨u, hu⟩ := eq203 h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with fn94
    · exact aux154 h3 v fn94 o ho
    · exact hx v fn94 (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((aux154 h3 v).trans (ite_self _).symm)⟩

include hb in
theorem cat_eq_gt_one (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.fn161 x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := eq203 hx
    exact hb u v
  have h1 := sSup_eqGt_eq_gt_one_eq_sSup (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (ne_zero47 h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine sSup_le_sSup6 φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => cat_eq_eqGt_eq ho m₀ hb x hx) (fun x hx => by_contra fun x2 => hx ?_)
      (ne_zero47 ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := eq203 x2
    exact fun v fn94 _ => ite_eq_right fn94
  · refine φ.sSup_le_sSup7 (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (eqGt_ne_zero (ne_zero47 h0)) fun _ _ => le_rfl
    rw [cat_eq_eqGt_eq ho m₀ hb _ fun v fn94 hm => ite_eq_left ⟨fn94, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun x2 => ?_)
    have h2 := hb' _ x2
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact ite_eq_ite (forall₂_congr fun u hu => forall₂_congr fun v fn94 => by simp [hu, fn94])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact ite_eq_ite (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases fn94 : v = o <;> simp [fn94]

end cat
end Struct28
end CoreLib.Networks.NSFinsetInlFalse
