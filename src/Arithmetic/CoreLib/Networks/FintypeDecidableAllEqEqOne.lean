module

public import Arithmetic.CoreLib.Networks.LogAbsExists
import Arithmetic.CoreLib.Networks.FintypeDecidableAbsInlLogAbsInl

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section sumEqOne
variable {A : Type} [Fintype A]

open Classical in
private theorem sumEq_eq_gt_zero (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    sumEqOne T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [sumEqOne, sum_eq_single fun v => z (v, a₀)]
  · exact NSFn3.ite_eq_ite Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem sumEq_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : sumEqOne T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [sumEq_eq_gt_zero T (Classical.arbitrary A)] using hx

private theorem sumEq_tensorProd_eq_tensorProd [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    sumEqOne (tensorProd S T) A = tensorProd (sumEqOne S A) (sumEqOne T A) := by
  funext z
  simp only [tensorProd, sumEq_eq_gt_zero _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact NSFn3.ite_eq_ite ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem sumEq_powerOf_eq_powerOf [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : sumEqOne (powerOf n T) A = powerOf n (sumEqOne T A) := by
  funext z
  simp only [powerOf, sumEq_eq_gt_zero _ (Classical.arbitrary A), prod_ite_zero]
  exact NSFn3.ite_eq_ite ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end sumEqOne

private theorem prod_one_zero_eq {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (NSFn3.ite_eq_ite h)

theorem FintypeDecidableEqNonempty.tensorProd {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → Plane} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : FintypeDecidableEqNonempty G S y c) (h' : FintypeDecidableEqNonempty G T y c') : FintypeDecidableEqNonempty G (tensorProd S T) y (c + c') := by
  intro A _ _ _ k
  rw [sumEq_tensorProd_eq_tensorProd, G.mul _ _ _ hS hT, G.mul _ _ _ (sumEq_ne_zero hS) (sumEq_ne_zero hT)]
  linarith [h A k, h' A k]

theorem FintypeDecidableEqNonempty.powerOf {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → Plane} {c : ℝ} (hT : T ≠ 0) (h : FintypeDecidableEqNonempty G T y c)
    (n : ℕ) : FintypeDecidableEqNonempty G (powerOf n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [sumEq_powerOf_eq_powerOf, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem fintypeDecidable_allEq_eq_one (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → Plane) :
    FintypeDecidableEqNonempty G (allEq (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if fn94 : v ∈ S then none else some ⟨v, mem_compl.2 fn94⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases fn94 : v ∈ S <;> simp [D, idx, fn94, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ fn94)
  have block : ∀ i, G.val (defSumLogStruct (allEq (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (NSFn3.fn269 y (D i) + halfPerimeter k) * Real.log (Fintype.card M) := fun i => by
    rw [G.defSum_allEq_eq_gt, NSFn3.eq_gt_eq3 G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      NSFn3.eq_gt_one_add y k (hD i) univ_nonempty, halfPerimeter_eq_mul_range2, ← Set.image_univ, ← coe_univ]
    rfl
  have res : ExistsImpEq (aux3 (X := fun _ _ => M) fun i => allEq (A := M) (D i ×ˢ (univ : Finset A)))
      (sumEqOne (allEq (A := M) S) A) := ExistsImpEq.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [aux3, sumEq_eq_gt_zero _ a₀, allEq, ← ite_and]
    refine prod_one_zero_eq ⟨fun h => ⟨fun v a => ?_, fun u hu v fn94 => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 fn94]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.eq52 res _)
  have h6 : ∀ v, NSFn3.fn269 y {v} = 0 := fun v => by rw [NSFn3.fn269, coe_singleton, Set.image_singleton, mul_eq_zero19]
  rw [G.aux3 _ fun i => allEq_eq_ne_zero _, G.defSum_allEq_eq_gt, NSFn3.eq_gt_eq3 G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, h6, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem FintypeDecidableEqNonempty.extend2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → Plane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : FintypeDecidableEqNonempty G S y c ↔ FintypeDecidableEqNonempty G T y c := by
  classical
  have base := G.congr ⟨ExistsImpEqGtDef.extend2 e he h h0, ExistsImpEqGtDef.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, sumEqOne S A (fun p => e p.1 (z p)) = sumEqOne T A z := fun z => by
    simp only [sumEq_eq_gt_zero _ a₀, h]
    exact NSFn3.ite_eq_ite (forall₂_congr fun v _ => (he v).eq_iff)
  have h6 : ∀ z, sumEqOne S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [sumEq_eq_gt_zero _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have fn134 : ExistsImpAndExistsImpTheoremImp (sumEqOne S A) (sumEqOne T A) := ⟨ExistsImpEqGtDef.extend2 (fun p : V × A => e p.1) (fun p => he p.1) h' h6,
    ExistsImpEqGtDef.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr fn134]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem NeZeroLe.le108 (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (defSumLogStruct T (absInlFalse ξ L)) ≤ (L - 1) * logAbsExists T (.inl true) + logAbsExists T (.inl false) + integralIoiZero T ξ +
      logAbsExists T (.inl false) * Y ^ 2 / 4 := NSFn3.defSum_absInl_le_sub h G hL

theorem NeZeroLe.fn134 (h : NeZeroLe T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (h6 : logAbsExists T (.inl false) ≤ logAbsExists T (.inl true) + δ) (hQ : ∀ s, logAbsExists T (.inl s) * Y ^ 2 ≤ Q) :
    Imp T (absInlFalse ξ L) (L * logAbsExists T (.inl true) + integralIoiZero T ξ - D)
      (logAbsExists T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => NSFn3.fintypeDecidable_absInl_logAbs_inl h G hL h6 hQ hf hD hδ
end chain

end CoreLib.Networks
