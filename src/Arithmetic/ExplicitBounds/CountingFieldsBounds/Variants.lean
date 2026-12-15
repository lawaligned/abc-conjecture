import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeDecidableImpFintypeFin

noncomputable section
open scoped Classical

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FintypeFinImpMvPolynomialImp
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι : Type} [Fintype ι]

theorem pderiv_aeval_eq_aeval_pderiv {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem aeval_eq_aeval_eq {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_pderiv_mvPolynomial_eq {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem aeval_pderiv_add_mvPolynomial {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, aeval_pderiv_mvPolynomial_eq]

theorem sum_mul_aeval_pderiv_mvPolynomial_eq {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [aeval_pderiv_mvPolynomial_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem sum_mul_aeval_pderiv {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [aeval_pderiv_add_mvPolynomial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem sum_mul_aeval_pderiv_aeval_eq_comp {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = fn164 y (u ∘ coord) p := by
  have h8 : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [aeval_eq_aeval_eq]; simp only [hy]
  simp only [pderiv_aeval_eq_aeval_pderiv, map_sum, map_mul, h8, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, fn164, Function.comp_apply]

theorem add_mvPolynomial_totalDegree_le {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ sumMemSupportCoeffNatAbs (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (sumMem_add_le_sumMem_add_sumMem2 _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, sumMem_monomial_eq_natAbs, sumMem_monomial_eq_natAbs]
    simp

theorem pred_one_mvPolynomial {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : NSEq.Pred11 N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show sumMemSupportCoeffNatAbs (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, sumMem_monomial_eq_natAbs]
  simp; omega

theorem pred10 {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : Bounded2 c P) :
    NSEq.Pred11 N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev Pred49 := {l : ι // l ∉ Set.range e}

abbrev Struct53 := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev Variants2 := Pred49 e ⊕ Unit ⊕ Struct53 y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem add_shift_ne_zero (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem shift_natAbs_le_one (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem card_eq_add_card : Fintype.card ι = s + Fintype.card (Pred49 e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (Pred49 e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ Variants2 e y ξ)

def coordOf (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem coordOf_eq_inl (a : Fin s) : coordOf e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [coordOf, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem coordOf_eq_inr_symm (l : Pred49 e) : coordOf e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [coordOf, dif_neg l.2]

def value2 : Variants2 e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def eqEq4 : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => value2 e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (coordOf e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem aeval_subst_eq (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (eqEq4 e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, coordOf_eq_inl, eqEq4, shift, hy a]
  · have := coordOf_eq_inr_symm e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, eqEq4, value2]

omit [Fintype ι] [Fintype Φ] in
theorem aeval_eqEq_aeval_subst (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (eqEq4 e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [aeval_eq_aeval_eq]; simp only [aeval_subst_eq e y ξ E hy]

omit [Fintype Φ] in
theorem sum_mul_aeval_eqEq_pderiv_aeval_subst (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (eqEq4 e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        fn164 y (u ∘ coordOf e y ξ E) P :=
  sum_mul_aeval_pderiv_aeval_eq_comp _ _ _ _ (aeval_subst_eq e y ξ E hy) (fun _ _ => aeval_pderiv_add_mvPolynomial _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def absInlEqGtAeval : Variants2 e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem sum_mul_aeval_eqEq_pderiv_absInl_inl (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : Pred49 e) :
    ∑ m, u m * aeval (eqEq4 e y ξ E) (pderiv m (absInlEqGtAeval e y ξ E ρ (.inl l))) =
      fn164 y (u ∘ coordOf e y ξ E) (ρ l) :=
  sum_mul_aeval_eqEq_pderiv_aeval_subst e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem sum_mul_aeval_eqEq (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (eqEq4 e y ξ E) (pderiv m (absInlEqGtAeval e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  sum_mul_aeval_pderiv _ _ _ _

omit [Fintype Φ] in
theorem sum_mul_aeval_eqEq_pderiv_absInl_inr (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : Struct53 y ξ) :
    ∑ m, u m * aeval (eqEq4 e y ξ E) (pderiv m (absInlEqGtAeval e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - fn164 y (u ∘ coordOf e y ξ E) (ξ i) := by
  simp only [absInlEqGtAeval, map_sub, mul_sub, Finset.sum_sub_distrib, sum_mul_aeval_pderiv_mvPolynomial_eq,
      sum_mul_aeval_eqEq_pderiv_aeval_subst e y ξ E hy]

def eqGtEqGtMap_add' (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (Pred49 e → ℚ) where
  toFun v := (fun a => v (e a), fun l => fn164 y v (ρ l))
  map_add' v w := by
    ext <;> simp [fn164, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [fn164, Finset.mul_sum, mul_assoc]

theorem injective_eqGt {ρ : ι → MvPolynomial ι ℤ} (hT : Not_memAevalEq (Finset.univ.map e) ρ y) :
    Function.Injective (eqGtEqGtMap_add' e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v fn94
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst fn94) a
    simpa [eqGtEqGtMap_add'] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd fn94) ⟨i, hi'⟩
    simp only [eqGtEqGtMap_add', LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem surjective_eqGt {ρ : ι → MvPolynomial ι ℤ} (hT : Not_memAevalEq (Finset.univ.map e) ρ y) :
    Function.Surjective (eqGtEqGtMap_add' e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (injective_eqGt e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_eq_add_card e]

theorem eq_one_zero_and {ρ : ι → MvPolynomial ι ℤ} (hT : Not_memAevalEq (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : Pred49 e),
        fn164 y (v a) (ρ l) = 0 := by
  choose v fn94 using fun a : Fin s => surjective_eqGt e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (fn94 a)) b
    simpa [eqGtEqGtMap_add'] using this
  · have := congrFun (congrArg Prod.snd (fn94 a)) l
    simp only [eqGtEqGtMap_add', LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem linearIndependent3 {v : Fin s → ι → ℚ}
    (fn94 : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [fn94]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem aeval_eqEq_eqGt_eq (hy : ∀ a, y (e a) ≠ 0) (hT : Not_memAevalEq (Finset.univ.map e) ρ y) :
    aeval (eqEq4 e y ξ E) (NS393.Zero4.eqGt
        fun k => absInlEqGtAeval e y ξ E ρ (E k)) ≠ 0 := by
  rw [NS393.Zero4.eqGt, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have h8 : ∀ q, ∑ m, u m * aeval (eqEq4 e y ξ E) (pderiv m (absInlEqGtAeval e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have fn94 : u ∘ coordOf e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [coordOf_eq_inl, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := h8 (.inl ⟨i, hi'⟩)
      rw [sum_mul_aeval_eqEq_pderiv_absInl_inl e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun fn94 l
    simpa [coordOf_eq_inr_symm, u] using this
  · have := h8 (.inr (.inl t))
    rw [sum_mul_aeval_eqEq] at this
    simpa [u] using this
  · have := h8 (.inr (.inr i))
    rw [sum_mul_aeval_eqEq_pderiv_absInl_inr e y ξ E ρ hy, fn94] at this
    simpa [fn164, u] using this

def absInlEq6 (v : Fin s → ι → ℚ) (a : Fin s) : Variants2 e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => fn164 y (v a) (ξ i)

def tangent2 (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      absInlEq6 e y ξ v a (E k)

omit [Fintype Φ] in
theorem tangent2_comp_coordOf_eq {v : Fin s → ι → ℚ} (fn94 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    tangent2 e y ξ E v a ∘ coordOf e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [tangent2, coordOf_eq_inl, fn94]
  · have h' : coordOf e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := coordOf_eq_inr_symm e y ξ E ⟨l, h⟩
    simp [tangent2, h', absInlEq6]

omit [Fintype Φ] in
theorem oneZero_eq_gt_absInl (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (fn94 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (h6 : ∀ a (l : Pred49 e), fn164 y (v a) (ρ l) = 0) :
    NS393.NSAddLePow.OneZero
        (fun k => absInlEqGtAeval e y ξ E ρ (E k)) (eqEq4 e y ξ E) (tangent2 e y ξ E v) := by
  refine ⟨fun a b => by simp [tangent2], fun a k => ?_⟩
  have key : ∀ q, ∑ m, tangent2 e y ξ E v a m * aeval (eqEq4 e y ξ E)
      (pderiv m (absInlEqGtAeval e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [sum_mul_aeval_eqEq_pderiv_absInl_inl e y ξ E ρ hy, tangent2_comp_coordOf_eq e y ξ E fn94]
      exact h6 a l
    · rw [sum_mul_aeval_eqEq]
      simp [tangent2, absInlEq6]
    · rw [sum_mul_aeval_eqEq_pderiv_absInl_inr e y ξ E ρ hy, tangent2_comp_coordOf_eq e y ξ E fn94]
      simp [tangent2, absInlEq6]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem pred_one_subst {N : ℕ} (hN : 2 ≤ N) (l : ι) : NSEq.Pred11 N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := add_mvPolynomial_totalDegree_le (coordOf e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := shift_natAbs_le_one y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem pred_mul_add_absInl {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, NSEq.Pred11 N b (ρ i))
    (hξ : ∀ i, Bounded2 c (ξ i))
    (q : Variants2 e y ξ) : NSEq.Pred11 N (2 * (b + c) + 2) (absInlEqGtAeval e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (NSEq.mvPolynomial6 ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (pred_one_subst e y ξ E hN)
    exact (NSEq.mvPolynomial6 _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [absInlEqGtAeval]
    obtain ⟨h1, h2⟩ := add_mvPolynomial_totalDegree_le (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (NSEq.mvPolynomial6 ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (pred10 hN (hξ i))
      (pred_one_subst e y ξ E hN)
    have hn := (NSEq.mvPolynomial6 _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (NSEq.mvPolynomial6 _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (pred_one_mvPolynomial hN _) hn
    simp only [absInlEqGtAeval]
    rw [sub_eq_add_neg]
    exact (NSEq.mvPolynomial6 _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem aeval_eqEq_absInl_eq (hy : ∀ a, y (e a) ≠ 0) (hT : Not_memAevalEq (Finset.univ.map e) ρ y)
    (q : Variants2 e y ξ) :
    aeval (eqEq4 e y ξ E) (absInlEqGtAeval e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [absInlEqGtAeval]
    rw [aeval_eqEq_aeval_subst e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [absInlEqGtAeval, eqEq4, value2]
  · simp only [absInlEqGtAeval]
    rw [map_sub, aeval_eqEq_aeval_subst e y ξ E hy]
    simp [eqEq4, value2]

omit [Fintype ι] [Fintype Φ] in
theorem eqEq_ne_zero2 (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : eqEq4 e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [eqEq4, value2] using add_shift_ne_zero y l
    · norm_num [eqEq4, value2]
    · simpa [eqEq4, value2] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem bounded2_add_and_eqEq {c : ℕ} (hξ : ∀ i, Bounded2 c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, Bounded2 (c + 2) P ∧ eqEq4 e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (NSEq.mvPolynomial6 ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (pred_one_mvPolynomial le_rfl _)
        (by omega),
      by simp [eqEq4]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [eqEq4, value2]
      obtain ⟨h1, h2⟩ := add_mvPolynomial_totalDegree_le (l : ι) (shift y l)
      have := shift_natAbs_le_one y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [eqEq4, value2]⟩
      show sumMemSupportCoeffNatAbs (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, sumMem_monomial_eq_natAbs]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (NSEq.mvPolynomial6 ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [eqEq4, value2]⟩

end System

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FintypeFinImpMvPolynomialImp

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 CountingFieldsBounds2.TowerConstants2.FintypeFinImpMvPolynomialImp

theorem fintypeFin : FintypeFinImpMvPolynomialImp := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, x2, h6⟩ := eq_one_zero_and e y hT
  let E := (Fintype.equivFin (Variants2 e y ξ)).symm
  refine ⟨v, Fintype.card (Variants2 e y ξ), fun k => absInlEqGtAeval e y ξ E ρ (E k), eqEq4 e y ξ E,
    tangent2 e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), linearIndependent3 e x2,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨pred_mul_add_absInl e y ξ E ρ hN hρ hξ (E k), aeval_eqEq_absInl_eq e y ξ E ρ hy hT (E k)⟩,
    aeval_eqEq_eqGt_eq e y ξ E ρ hy hT, eqEq_ne_zero2 e y ξ E hy, oneZero_eq_gt_absInl e y ξ E ρ hy x2 h6,
    fun a => rfl, fun i => ⟨by simp [eqEq4, value2], fun a => by simp [tangent2, absInlEq6]⟩,
    bounded2_add_and_eqEq e y ξ E hξ⟩
  have h1 := card_eq_add_card e
  have h2 : Fintype.card (Struct53 y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [Variants2, Fintype.card_sum, Fintype.card_unit]
  omega

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2

end
