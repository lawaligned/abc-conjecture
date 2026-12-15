module

public import Arithmetic.CoreLib.Networks.AbsEqVariable

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq7
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M] {T : fn2 B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem powerOf_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.powerOf n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem memAnd_eq_sum_mem (T : fn2 B Z W V X) (node : A → B) (arg65 : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (x : ∀ p, fn206 X (fun _ : A => M) p) :
    (T.memAndInr node arg65).fn39 u θ x = ∑ m ∈ Fintype.piFinset arg65, if ∀ a, x (.inr a) = m (node a) then
      T.fn39 (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [fn2.fn39, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) fun _ => M).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm, ← sum_subset (subset_univ (Fintype.piFinset arg65))]
  · refine sum_congr rfl fun m hm => ?_
    rw [Fintype.mem_piFinset] at hm
    by_cases hx : ∀ a, x (.inr a) = m (node a) <;> simp [fn2.memAndInr, fn2.fn39, hm, hx]
  · intro m _ hm
    rw [Fintype.mem_piFinset] at hm
    simp [fn2.memAndInr, hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem nonempty3 {node : A → B} {arg65 : B → Finset M} {u : B → Z × M → W} {θ : B → Z × M → ℚ}
    (h : (T.memAndInr node arg65).fn39 u θ ≠ 0) (b : B) : (arg65 b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [memAnd_eq_sum_mem, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty, Pi.zero_apply]

omit [Fintype W] in
theorem fintypeImp_eq_gt2 (F : ImpZeroImp Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G) (h : ∀ u θ, T.fn39 u θ ≠ 0 → F.val (defSumLogStruct (T.fn39 u θ) y) ≤ s) :
    FintypeImpFinsetImpMemAnd F T y node pos s fun _ => G := by
  classical
  intro M _ arg65 u θ h0
  let C : (B → M) → (∀ v, X v) → ℚ := fun m => T.fn39 (fun b z => u b (z, m b)) fun b z => θ b (z, m b)
  let S : Fintype.piFinset arg65 → (∀ p, fn206 X (fun _ : A => M) p) → ℚ := fun m x =>
    if ∀ a, x (.inr a) = m.1 (node a) then C m fun v => x (.inl v) else 0
  have hsum : (T.memAndInr node arg65).fn39 u θ = ∑ m, S m := funext fun x => by
    rw [memAnd_eq_sum_mem, Finset.sum_apply, ← sum_coe_sort]
  have arg18 : ∀ m, S m ≠ 0 → F.val (defSumLogStruct (S m) (Sum.elim y pos)) ≤ s := fun m hm => by
    have hC : C m ≠ 0 := fun hC => hm (funext fun x => by simp [S, hC])
    refine le_trans (F.defSum_le_defSum_comp Sum.inl (S m) (C m)
      (fun p => match p with | .inl _ => fun _ => 1 | .inr a => fun μ => if μ = m.1 (node a) then 1 else 0)
      (fun _ a => a) (fun x => ?_) _) (h _ _ hC)
    simp [S, Fintype.prod_sum_type, Fintype.prod_boole]
  have hle := F.sum_le7 S (Sum.elim y pos) arg18 (hsum ▸ h0)
  rw [← hsum, Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod, Real.log_prod fun b _ =>
    Nat.cast_ne_zero.2 (nonempty3 h0 b).card_pos.ne'] at hle
  rw [← mul_sum]
  refine hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG ?_))
  exact sum_nonneg fun b _ => Real.log_natCast_nonneg _

open Classical in
private def absInlEq3 (node : A → B) (arg65 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ) (z : B → Z)
    (w : B → W) : V ⊕ B → (∀ p, fn206 X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ arg65 b, if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem push_map_memAnd_eq (T : fn2 B Z W V X) (node : A → B) (arg65 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, fn206 X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.memAndInr node arg65).fn39 u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, absInlEq3 node arg65 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  simp only [push, memAnd_eq_sum_mem, Fintype.prod_sum_type, absInlEq3, prod_const_one, one_mul, prod_univ_sum,
    sum_mul, Fintype.prod_ite_zero, Sum.map_inl, Sum.map_inr, id]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hiff : ∀ (z : B → Z) (w : B → W),
      (∀ b, (∀ a, node a = b → ξ (.inr b) (.inr a) = m b) ∧ u b (z b, m b) = w b) ↔
        (∀ a, ξ (.inr (node a)) (.inr a) = m (node a)) ∧ (fun b => u b (z b, m b)) = w := fun z w => by
    rw [forall_and, funext_iff]
    exact and_congr_left' ⟨fun h a => h _ a rfl, fun h b a hab => hab ▸ h a⟩
  simp only [hiff, Fintype.sum_prod_type]
  by_cases hx : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [hx, fn2.fn39]

theorem fintypeImp_comp_add_elim (F : ImpZeroImp Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (defSumLogStruct (T z w) y) ≤ s) : FintypeImpFinsetImpMemAnd F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ arg65 u θ h0
  have h6 : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  let S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, fn206 X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, absInlEq3 node arg65 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hsum : push (Sum.map id node) ((T.memAndInr node arg65).fn39 u θ) = ∑ l, S l := funext fun ξ => by
    rw [push_map_memAnd_eq, Finset.sum_apply]
  have arg18 : ∀ l, S l ≠ 0 → F.val (defSumLogStruct (S l) (Sum.elim y c)) ≤ s := fun l _ =>
    (F.defSum_le_defSum_comp Sum.inl (S l) (T l.1 l.2) _ (fun v a => a (.inl v)) (fun _ => rfl) _).trans (h _ _)
  have hle := F.sum_le7 S (Sum.elim y c) arg18 (hsum ▸ push_ne_zero h0 _)
  rw [← hsum, F.push', ← h6] at hle
  simpa using hle

theorem defSum_le_mul_sum (F : ImpZeroImp Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (defSumLogStruct S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [F.impFintypeDecidableEqFintypeImp S y fun u => hV.elim u]
  · exact F.le_mul13 (Struct33.existsFinset_sumLog (defSumLogStruct S y)) (y v₀) (F.zero_le8 y) (F.le140 y v₀)

theorem zero_le_and_fintype (F : ImpZeroImp Q) (T : fn2 B Z W V X) (y : V → Q) (c : B → Q) : ∃ C, 0 ≤ C ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      FintypeImpFinsetImpMemAnd F (T.powerOf n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))), ?_, fun A _ _ node n => ?_⟩
  · exact add_nonneg (mul_nonneg (F.zero_le8 _) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.zero_le8 _) (Real.log_natCast_nonneg _))
  · convert fintypeImp_comp_add_elim F y node c fun z w => defSum_le_mul_sum F (T.powerOf n z w) y using 1
    have hcard : Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) = Fintype.card ((B → Z) × (B → W)) ^ n := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm]
    simp only [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
    ring

omit [Fintype W] in
theorem fintypeImp_tov412880_eq_gt {F : Flat} {y : V → Plane} {node : A → B} {pos pos' : A → Plane} {s s' τ : ℝ} {r r' : B → ℝ}
    (h : FintypeImpFinsetImpMemAnd F.toImpZeroImp T y node pos s r) (h' : FintypeImpFinsetImpMemAnd F.toImpZeroImp T y node pos' s' r') (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : FintypeImpFinsetImpMemAnd F.toImpZeroImp T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ arg65 u θ x2
  have hc := (F.plane_eq_gt_defSum ((T.memAndInr node arg65).fn39 u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 τ)
  have h6 : (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' =
      Sum.elim y fun a => (1 - τ) • pos a + τ • pos' a := by
    funext p
    rcases p with v | a
    · simp [← add_smul]
    · simp
  have e1 := mul_le_mul_of_nonneg_left (h M arg65 u θ x2) (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left (h' M arg65 u θ x2) h0
  simp only [h6, smul_eq_mul] at hc
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

end CoreLib.Networks.NSEq7
