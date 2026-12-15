module

public import Arithmetic.CoreLib.ExistsImpAndExistsImpTheoremImp

@[expose] public section

open Finset

namespace CoreLib.Def

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def one_one (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : one_one V ≠ 0 := fun h => by simpa [one_one] using congrFun h fun _ => ()

theorem existsImp_allEq_eq_univ [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    ExistsImpEq S (allEq (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (ExistsImpEq.aux16 fun a => ExistsImpEq.existsImp_eq_gt_prod (α a) (one_ne_zero' (V := V))).trans ?_
  exact ExistsImpEq.sub' (fun _ x => x.1) fun x => by simp [tensorProd, one_one]

theorem existsImp_push_allEq_eq [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    ExistsImpEq (push h (allEq (A := Bool) (univ : Finset V))) (allEq (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine existsImp_allEq_eq_univ (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v fn94 => fn94 ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, allEq, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem existsImp_fin_imp_eq (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    ExistsImpEq (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensorProd (powerOf k S) (powerOf (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine ExistsImpEq.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [tensorProd, powerOf]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem powerOf_add_eq_sum_of_exists [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, powerOf n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      ExistsImpEq (W k) (tensorProd (allEq (A := powersetCard k (univ : Finset (Fin n))) univ) (tensorProd (powerOf k S) (powerOf (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => ExistsImpEq.aux16 fun s => existsImp_fin_imp_eq S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [powerOf, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem allEq_eq_one_zero {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    allEq {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem falseEq_eq_aux_eq {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    falseEqTrue2 en A = aux3 (X := fun e _ => A e) fun e => allEq (A := A e) {en e false, en e true} := by
  funext z
  simp only [falseEqTrue2, aux3, allEq_eq_one_zero, Fintype.prod_boole]

theorem le_zero8 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end CoreLib.Def
