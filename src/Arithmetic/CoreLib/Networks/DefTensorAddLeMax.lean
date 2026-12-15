module

public import Arithmetic.CoreLib.Networks.EqGtElimTensorProd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : ImpFintypeDecidableEq P B G)

theorem le58 {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C) (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have l1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have field51 := (tendsto_const_nhds (x := b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (D + 1))).add l1).const_mul C)
  rw [add_zero, mul_zero, add_zero] at field51
  refine ge_of_tendsto field51 (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h2 := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left this hC) _)
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (zero_lt_one.trans_le hn')
  field_simp

theorem defTensor_tensorProd_eq_defTensor {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (fn2.defTensorProdEq B (tensorProd S T)) y = ψ.val (fn2.defTensorProdEq B S) y + ψ.val (fn2.defTensorProdEq B T) y := by
  rw [← ψ.mul y (defTensor_ne_zero_iff.2 hS) (defTensor_ne_zero_iff.2 hT)]
  exact eq397 ψ (Eq16.aux40 (Equiv.prodPUnit _).symm default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (Eq16.aux40 (Equiv.prodPUnit _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem defTensor_aux_eq_gt {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (fn2.defTensorProdEq B (aux3 (X := fun _ => X) T)) y = ∑ i, ψ.val (fn2.defTensorProdEq B (T i)) y := by
  rw [← prodEq_eq_sum ψ _ (fun i => defTensor_ne_zero_iff.2 (h i))]
  exact eq397 ψ (Eq16.aux40 (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (Eq16.aux40 (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def fn47 {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem eq99 {n : ℕ} {σ τ : Fin n → Bool} (h : fn47 σ = fn47 τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have h1 : Fintype.card {i // τ i = true} = Fintype.card {i // σ i = true} := (congrArg Fin.val h).symm
  have h2 : Fintype.card {i // τ i = false} = Fintype.card {i // σ i = false} := by
    have := Fintype.card_compl_eq_card_compl _ _ h1
    simpa only [Bool.not_eq_true] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (by cases c; exacts [h2, h1]),
    Equiv.ofFiberEquiv_map _⟩

theorem defTensor_add_le_max (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (h : S + T ≠ 0) :
    ψ.val (fn2.defTensorProdEq B (S + T)) y ≤ max (ψ.val (fn2.defTensorProdEq B S) y) (ψ.val (fn2.defTensorProdEq B T) y) +
      ψ.val (fn2.defTensorProdEq B (allEq (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [ψ.impFintypeDecidableEqFintypeImp _ y fun u => isEmptyElim u]
    exact add_nonneg (le_max_of_le_left (zero_le29 ..)) (zero_le29 ..)
  refine le58 1 hG.le fun n => ?_
  let t : (Fin n → Bool) → (∀ v, Fin n → X v) → ℚ := fun σ => aux3 (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ β : Bool, cond β S T ≠ 0 := fun β => by cases β <;> assumption
  have expand : fn2.defTensorProdEq B (aux3 (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k : Fin (n + 1), fn2.defTensorProdEq B (∑ σ : {σ // fn47 σ = k}, t σ) := by
    funext z w x
    simp only [Finset.sum_apply, fn2.defTensorProdEq, Fintype.sum_fiberwise fn47 fun σ => t σ x]
    simp only [t, aux3]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i β => cond β S T fun v => x v i]
    simp
  have h1 := defTensor_aux_eq_gt ψ (T := fun _ : Fin n => S + T) (fun _ => h) y
  have h0 := (defTensor_ne_zero_iff (B := B)).2 (aux_ne_zero (X := fun _ => X) (T := fun _ : Fin n => S + T) fun _ => h)
  rw [expand] at h1 h0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1, one_mul]
  refine (sum_le7 ψ hG _ y (fun k hk => ?_) h0).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨σ₀⟩ : Nonempty {σ // fn47 σ = k} := by
    by_contra h6
    rw [not_nonempty_iff] at h6
    exact hk (by rw [sum_of_isEmpty]; rfl)
  have : Nonempty {σ // fn47 σ = k} := ⟨σ₀⟩
  have r1 : ∀ σ : {σ // fn47 σ = k}, ExistsImpEq (t σ) (t σ₀) := fun σ => by
    obtain ⟨e, he⟩ := eq99 (σ.2.trans σ₀.2.symm)
    refine ExistsImpEq.sub' (fun v a i => a (e i)) fun x => ?_
    simp only [t, aux3, ← he]
    exact (e.prod_comp fun i => cond (σ.1 i) S T fun v => x v i).symm
  have r2 : ExistsImpEq (allEq (A := {σ // fn47 σ = k}) (univ : Finset V)) (powerOf n (allEq (A := Bool) univ)) :=
    (existsImp_allEq_eq_allEq _ (Fintype.card_subtype_le _)).eq52.trans (existsImp_powerOf_allEq_eq univ n).2.eq52
  refine (le196 ψ (Eq16.defTensor4 (ExistsImpEq.aux16 r1))).trans ?_
  rw [defTensor_tensorProd_eq_defTensor ψ (allEq_eq_ne_zero _) (aux_ne_zero fun i => hc _), mul_add, add_comm]
  refine add_le_add ?_ ((le196 ψ (Eq16.defTensor4 r2)).trans_eq ?_)
  · rw [defTensor_aux_eq_gt ψ fun i => hc _]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    cases σ₀.1 i
    exacts [le_max_right .., le_max_left ..]
  · rw [powerOf_eq_aux_eq, defTensor_aux_eq_gt ψ fun _ => allEq_eq_ne_zero _]; simp

theorem aux404 (hG : 0 < G) : ∃ F : ImpZeroImp P, ψ.ImpFintypeDecidableEqFintypeImp F id id :=
  ⟨{ val := fun x => ψ.val (fn2.defTensorProdEq B x.T) x.y
     zero := fun y => ψ.zero y
     mono := fun _ _ _ h _ => le196 ψ (Eq16.defTensor4 h)
     mul := fun _ _ y hS hT => defTensor_tensorProd_eq_defTensor ψ hS hT y
     push := fun h _ y h0 => ψ.push h y (defTensor_ne_zero_iff.2 h0)
     add := fun _ _ y hS hT h => defTensor_add_le_max ψ hG y hS hT h
     impFintypeDecidableEqFintypeImp := fun T y h => ψ.impFintypeDecidableEqFintypeImp T y h }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem powerOf_mul_eq_prod_of_exists_eq (T : fn2 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.powerOf (m * ν)).fn39 u' θ' x =
        ∏ s, (T.powerOf ν).fn39 (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  classical
  refine ⟨fun b z k => u (finProdFinEquiv.symm k).1 b (fun i => z (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
    (finProdFinEquiv.symm k).2, fun b z => ∏ s, θ s b fun i => z (finProdFinEquiv (s, i)), fun b z => ?_,
    fun x => ?_⟩
  · by_cases h : ∀ s, θ s b (fun i => z (finProdFinEquiv (s, i))) = 1
    · exact Or.inr (prod_eq_one fun s _ => h s)
    · obtain ⟨s, hs⟩ := not_forall.1 h
      exact Or.inl (prod_eq_zero (mem_univ s) ((hθ ..).resolve_right hs))
  · let e : (B → Fin (m * ν) → Z) ≃ (Fin m → B → Fin ν → Z) :=
      { toFun := fun z s b i => z b (finProdFinEquiv (s, i))
        invFun := fun z b k => z (finProdFinEquiv.symm k).1 b (finProdFinEquiv.symm k).2
        left_inv := fun z => by funext b k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun z => by funext s b i; simp only [Equiv.symm_apply_apply] }
    simp only [fn2.fn39, fn2.powerOf]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_comm (s := (univ : Finset B)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl

end CoreLib.Networks.NSEq3
