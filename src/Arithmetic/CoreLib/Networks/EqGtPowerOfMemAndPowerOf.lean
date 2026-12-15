module

public import Arithmetic.CoreLib.Networks.OneMulLeExp

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem eqGt_powerOf_elim_powerOf (T : fn2 B Z W V X) (y : V → P) (n m : ℕ) :
    Eq16 (eqGtOne2 (T.powerOf n) (T.powerOf m)) (Sum.elim y y) (T.powerOf (n + m)) y :=
  (eqGt_elim_tensorProd ..).trans <| Eq16.aux40 (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (Eq3.aux140 (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [fn2.tensorProd, tensorProd, fn2.powerOf, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem powerOf_one (T : fn2 B Z W V X) (y : V → P) : Eq16 T y (T.powerOf 1) y :=
  Eq16.aux40 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (Eq3.aux140 (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [fn2.powerOf]

theorem powerOf_ne_zero {T : fn2 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.powerOf n ≠ 0 :=
  prodEq_ne_zero (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : ImpZeroImp P₀} (h6 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h6 hG

theorem impFintype_inl_and_le {J : Type} [Fintype J] (p₀ : P₀) {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → EqInrImp y φ → sumIsLeftImp y φ ((T.powerOf n).fn39 u θ) ≠ 0 →
      F.val (defSumLogStruct (sumIsLeftImp y φ ((T.powerOf n).fn39 u θ)) (eq23 p₀ y)) ≤ n * s) :
    ∃ ψ : ImpFintypeDecidableEq (P₀ ⊕ J) B G, ψ.ImpFintypeDecidableEqFintypeImp F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → Struct25 (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.powerOf n, y⟩, n * s)
  have b : Struct64 F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, powerOf_ne_zero h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, eqGt_powerOf_elim_powerOf T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : Eq16 (T.powerOf 0) y (defTensorEqGt B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          Eq16.aux40 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [fn2.powerOf, defTensorEqGt, fn2.defTensorProdEq]
        obtain ⟨u, θ, φ, -, -, hle⟩ := eqInr_and_sumIs_ne F p₀ (Eq16.trans H e) hR
        rw [F.impFintypeDecidableEqFintypeImp (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, h8, hle⟩ := eqInr_and_sumIs_ne F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ h8)
  obtain ⟨ψ, hψ, hb⟩ := of_exists7 p₀ h6 hG b
  exact ⟨ψ, hψ, (le196 ψ (powerOf_one T y)).trans ((hb _ ⟨1, rfl⟩ (powerOf_ne_zero h0 1)).trans_eq (by simp [o]))⟩

omit h6 hG in
theorem sumIs_inl_comp_eq (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumIsLeftImp (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [sumIsLeftImp, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit h6 hG in
theorem eqGt_powerOf_memAnd_powerOf {M' : Type} [Fintype M] [Fintype M'] (T : fn2 B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (arg65 : B → Finset M) (f3 : B → Finset M') :
    Eq16 (eqGtOne2 ((T.powerOf n).memAndInr node arg65) ((T.powerOf m).memAndInr node f3)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.powerOf (n + m)).memAndInr node fun b => arg65 b ×ˢ f3 b) (Sum.elim y pos) := by
  refine ((memAnd_eqGt2 ..).eqGt_elim_y''_eqGt_elim.trans (memAnd_eqGt2 ..).eqGt_elim_y''_eqGt).trans (Eq16.trans ?_ (eqGt_memAnd ..))
  refine Eq16.trans ?_ ((eqGt_powerOf_elim_powerOf T y n m).eqGt_elim_y''_eqGt_elim.trans
    ((eqGt_elim_tensorProd ..).trans (eq_gt_tensorProd_and node pos arg65 f3).2).eqGt_elim_y''_eqGt)
  refine Eq16.aux40 (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => fn43 (fn43 (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (fn43 (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem impFintype_and_le_and_div_eq_gt [Nonempty V] {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, FintypeImpFinsetImpMemAnd F (T.powerOf n) y node pos (n * s) r) :
    ∃ ψ : ImpFintypeDecidableEq P₀ B G, ψ.ImpFintypeDecidableEqFintypeImp F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (arg65 : B → Finset M), Struct25 (P₀ ⊕ Empty) B × ℝ := fun n M _ arg65 =>
    (⟨_, _, _, _, (T.powerOf n).memAndInr node arg65, y'⟩, n * s + ∑ b, r b * Real.log (arg65 b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {arg65 : B → Finset M}, (∀ b, (arg65 b).Nonempty) →
      (T.powerOf n).memAndInr node arg65 ≠ 0 := fun n M _ arg65 hM =>
    (eqGt_memAnd _ node arg65 y').ne_zero14 (eqGt_ne_zero2 (powerOf_ne_zero h0 n) (ne_zero36 node hM))
  have b : Struct64 F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (arg65 : B → Finset M),
      (∀ b, (arg65 b).Nonempty) ∧ w = o n M arg65} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, arg65, hM, rfl⟩ _ ⟨m, M', _, f3, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => arg65 b ×ˢ f3 b,
        fun b => (hM b).product (hM' b), rfl⟩,
        eqGt_powerOf_memAnd_powerOf T _ node _ n m arg65 f3, le_of_eq ?_⟩
      have e : ∀ b, Real.log (arg65 b ×ˢ f3 b).card = Real.log (arg65 b).card + Real.log (f3 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, arg65, hM, rfl⟩ R hR H
      have H' : Eq16 (fn2.defTensorProdEq B R.T) (Sum.inl ∘ R.y) ((T.powerOf n).memAndInr node arg65) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, h8, hle⟩ := eqInr_and_sumIs_ne F p₀ H' hR
      rw [sumIs_inl_comp_eq] at h8 hle
      exact hle.trans (h n M arg65 u θ h8)
  obtain ⟨ψ, hψ, hb⟩ := of_exists7 p₀ h6 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {arg65 : B → Finset M}, (∀ b, (arg65 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (fn225 node arg65) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (arg65 b).card := fun n M _ arg65 hM => by
    rw [← pow, ← eqGt_elim_eq_add ψ (powerOf_ne_zero h0 n) (ne_zero36 node hM)]
    exact (le196 ψ (eqGt_memAnd ..)).trans (hb _ ⟨n, M, _, arg65, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.pullback Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (arg65 := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := zero_le29 ψ (fn225 node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (arg65 := eqUnivFalse b) fun b' => ⟨false, by unfold eqUnivFalse; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [eqUnivFalse, hb]) (by simp)] at this
    rw [ImpFintypeDecidableEq.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (le196 ψ (neImp_div_eq_gt node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [eqUnivFalse]))

end CoreLib.Networks.NSEq3
