module
public import Arithmetic.V.Fn.OneEqExpSubOneAndEq

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V.NSDefEqEq

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [Struct69 K F] {t : F}
set_option linter.unusedSectionVars false

structure DefEqEq (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (t : F) : Prop where
  tr : Transcendental K t

def OneEqExp (f : F) (D : impVariableDef K F) : Prop := ∀ v : fn3 K F, v.1 f = WithZero.exp (-D v)

def ExpEqMax (t : F) (H : impVariableDef K F) : Prop := ∀ v : fn3 K F, WithZero.exp (H v) = max 1 (v.1 t)

theorem DefEqEq.fin (h : DefEqEq K t) : FiniteDimensional K⟮t⟯ F := finiteDimensional4 h.tr

theorem DefEqEq.defEq2 (_ : DefEqEq K t) {u : F} (hu : Transcendental K u) : DefEqEq K u := ⟨hu⟩

theorem DefEqEq.inv2 (h : DefEqEq K t) : DefEqEq K t⁻¹ := ⟨fun c => h.tr (IsAlgebraic.inv_iff.1 c)⟩

theorem DefEqEq.aux113 (h : DefEqEq K t) (a : K) : ∃ P : fn3 K F, P.1 (t - algebraMap K F a) < 1 :=
  V.aux113 h.tr a

theorem DefEqEq.lead (_ : DefEqEq K t) (D : impVariableDef K F) (P : fn3 K F) : ∃ l : eqGtEq4 D →ₗ[K] K,
    (∀ f : eqGtEq4 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : eqGtEq4 D, l f = 0 ↔ (f : F) ∈ eqGtEq4 (D - pointOf P) := V.lead D P

theorem DefEqEq.one_sub_algebraMap_lt_one (_ : DefEqEq K t) (P : fn3 K F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap K F (P.ev f)) < 1 := P.one_sub_algebraMap_lt_one hf

open WithZero Polynomial

theorem zero_le36 {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun x _ => h x

theorem indic {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) : p D := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (zero_le36 hD)
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have k : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e
        simp
        omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ k (ih k (by rw [map_sub, hN, Finsupp.degree_single]; omega))

theorem one_algebraMap_le_one (P : fn3 K F) (a : K) : P.1 (algebraMap K F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem exists_eq_algebraMap_or (K : Type) {F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : F) :
    (∃ a, f = algebraMap K F a) ∨ Transcendental K f := by
  refine (em (IsAlgebraic K f)).imp (fun h => ?_) id
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  exact ⟨a, ha.symm⟩

theorem one_aeval_le_one4 (P : fn3 K F) {x : F} (h : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (one_algebraMap_le_one P _) (pow_le_one' h _)

theorem eqEq18 (S : Finset (fn3 K F)) {P Q : fn3 K F} (hQ : P ≠ Q) :
    ∃ b, P.1 b = 1 ∧ Q.1 b < 1 ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
  classical
  obtain ⟨a, a1, a2⟩ : ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := by
    by_contra! e
    exact hQ (fn3.eq253 e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert P S).image fun R => R.ev a)
  have h6 : ∀ R : fn3 K F, 1 < R.1 a → 1 < R.1 (a - algebraMap K F c) := fun R e => by
    rwa [R.1.map_sub_eq_of_lt_left ((one_algebraMap_le_one R c).trans_lt e)]
  have h8 : ∀ R ∈ insert P S, R.1 a ≤ 1 → R.1 (a - algebraMap K F c) = 1 := fun R hR e =>
    le_antisymm (R.1.map_sub_le e (one_algebraMap_le_one R c)) (not_lt.1 fun e' =>
      hc (Finset.mem_image.2 ⟨R, hR, R.eq233 e'⟩))
  refine ⟨(a - algebraMap K F c)⁻¹, by rw [map_inv₀, h8 P (by simp) a1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (h6 Q a2), fun R hR => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (R.1 a) 1 with e | e
  · exact (h8 R (by simp [hR]) e).ge
  · exact (h6 R e).le

theorem lt_one_iff_le {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

theorem approx (S : Finset (fn3 K F)) (P : fn3 K F) (n : fn3 K F → ℤ) :
    ∃ z, P.1 z = exp (n P) ∧ ∀ Q ∈ S, Q.1 z ≤ exp (n Q) := by
  classical
  have u0 : P.u ^ (-n P) ≠ 0 := zpow_ne_zero _ fun e => by simpa [e] using P.one_eq_exp_sub_one_and_eq.1.symm
  have k : ∀ Q : fn3 K F, ∃ b, P.1 b = 1 ∧ Q.1 (P.u ^ (-n P) * b) ≤ exp (n Q) ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
    intro Q
    by_cases e : P = Q
    · refine ⟨1, map_one _, ?_, fun R _ => (map_one _).le⟩
      rw [← e, mul_one, map_zpow₀, P.one_eq_exp_sub_one_and_eq.1, ← exp_zsmul]
      simp
    obtain ⟨b, mulPowLe2, mulPow2, cardFinPowLePow⟩ := eqEq18 S e
    refine ⟨b ^ (log (Q.1 (P.u ^ (-n P))) - n Q).toNat, by rw [map_pow, mulPowLe2, one_pow], ?_,
      fun R hR => by rw [map_pow]; exact pow_le_one' (cardFinPowLePow R hR) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero Q.1).2 u0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (lt_one_iff_le.1 mulPow2) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b mulPowLe2 mulPow2 cardFinPowLePow using k
  refine ⟨P.u ^ (-n P) * ∏ Q ∈ S, b Q, ?_, fun Q hQ => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun Q _ => mulPowLe2 Q, map_zpow₀, P.one_eq_exp_sub_one_and_eq.1, ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hQ, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun R _ => cardFinPowLePow R Q hQ)).trans (mulPow2 Q)

theorem aux490 (S : Finset (fn3 K F)) {E : impVariableDef K F} (hE : 0 ≤ E) : E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0 := by
  refine indic (p := fun E : impVariableDef K F => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun c _ => Subsingleton.elim _ _⟩)
    (fun E P hE ih hS => ?_) hE
  have le : ∀ Q, E Q ≤ (E + pointOf P) Q := fun Q => by
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q
  have h9 : ∀ Q, 0 ≤ E Q := hE
  have hP : P ∈ S := hS (Finsupp.mem_support_iff.2 (by have := h9 P; simp; omega))
  obtain ⟨N, z, e, x2, mulDefEqFieldSub⟩ := ih fun Q hQ => hS (Finsupp.mem_support_iff.2 
    (((h9 Q).lt_of_ne' (Finsupp.mem_support_iff.1 hQ)).trans_le (le Q)).ne')
  obtain ⟨w, powMulField, mul_le_add5⟩ := approx S P fun Q => -E Q
  refine ⟨N + 1, Fin.cons w z, by simp [e], fun i Q hQ => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((mul_le_add5 Q hQ).trans ?_) (fun i => x2 i Q hQ) i
    rw [← exp_zero, exp_le_exp]
    simpa using h9 Q
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have k := mulDefEqFieldSub (fun i => c i.succ) fun Q hQ => by
    rw [← add_sub_cancel_left (c 0 • w) (∑ i : Fin N, c i.succ • z i)]
    refine Q.1.map_sub_le ((hc Q hQ).trans (exp_le_exp.2 (neg_le_neg (le Q)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (one_algebraMap_le_one Q _)).trans (mul_le_add5 Q hQ)
  have k' : ∀ i : Fin N, c i.succ = 0 := congrFun k
  funext i
  refine Fin.cases (by_contra fun c0 => ?_) k' i
  have := hc P hP
  simp only [k', zero_smul, Finset.sum_const_zero, add_zero] at this
  rw [Algebra.smul_def, map_mul, P.2.2 _ c0, one_mul, powMulField, exp_le_exp] at this
  simp at this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem degree_le_finrank {x : F} (h : DefEqEq K x) {E : impVariableDef K F} (hE : 0 ≤ E)
    (hx : ∀ P ∈ E.support, P.1 x ≤ exp (-E P)) : E.degree ≤ finrank K⟮x⟯ F := by
  obtain ⟨N, z, e, x2, mulDefEqFieldSub⟩ := aux490 E.support hE le_rfl
  have x0 : x ≠ 0 := fun e => h.tr (e ▸ isAlgebraic_zero)
  have k : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun n q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (mulDefEqFieldSub (fun i => (q i).coeff 0) fun Q hQ => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (Q.1.map_sum_le fun i _ => ?_)).trans (hx Q hQ)
      rw [map_mul]
      refine mul_le_one' (one_aeval_le_one4 Q ((hx Q hQ).trans ?_) _) (x2 i Q hQ)
      rw [← exp_zero, exp_le_exp]
      simpa using hE Q)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left x0⟩
  have k' : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (k 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := k _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := h.fin
  have li : LinearIndependent (Algebra.adjoin K {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, k' n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [e, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯).1
    li).fintype_card_le_finrank

theorem abs_one_lt_one {x : F} (h : DefEqEq K x) : {P : fn3 K F | P.1 x < 1}.Finite := by
  classical
  by_contra i
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq i (finrank K⟮x⟯ F + 1)
  have e : ∀ P, (∑ Q ∈ S, pointOf Q) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have := degree_le_finrank h (E := ∑ Q ∈ S, pointOf Q) (fun P => by rw [e]; split_ifs <;> simp) fun P hP => by
    rw [Finsupp.mem_support_iff, e] at hP
    rw [e]
    split_ifs at hP ⊢ with k
    · exact lt_one_iff_le.1 (hS k)
    · exact (hP rfl).elim
  simp [c] at this

theorem expEq_sub_zero {f : F} {D : impVariableDef K F} (h : OneEqExp f D) : ExpEqMax f ((-D) ⊔ 0) := fun v => by
  rw [h v, ← exp_zero, Finsupp.sup_apply, max_comm]
  exact (Monotone.map_max fun _ _ => exp_le_exp.2)

theorem oneEq_inv_sub {f : F} {D : impVariableDef K F} (h : OneEqExp f D) : OneEqExp f⁻¹ (-D) := fun v => by
  rw [map_inv₀, h v]
  simp

theorem ne_zero7 (h : DefEqEq K t) {f : F} {D : impVariableDef K F} (hD : OneEqExp f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, -⟩ := h.aux113 0
  simpa using (hD P).symm

theorem finrank_eq_finrank {x y : F} (h₁ : x ∈ K⟮y⟯) (h₂ : y ∈ K⟮x⟯) : finrank K⟮x⟯ F = finrank K⟮y⟯ F :=
  congrArg (fun K : IntermediateField K F => finrank K F)
    (le_antisymm (adjoin_simple_le_iff.2 h₁) (adjoin_simple_le_iff.2 h₂))

theorem eqGt_sub_pointOf_eq (h : DefEqEq K t) (P : fn3 K F) : eqGtEq4 (-pointOf P) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [mem_eqGt_iff_one] at hf
  rcases exists_eq_algebraMap_or K f with ⟨a, rfl⟩ | k
  · by_contra e
    have := hf P
    rw [P.2.2 a fun k => e (by simp [k]), ← exp_zero, exp_le_exp] at this
    simp at this
  · obtain ⟨Q, hQ⟩ := (h.defEq2 k).inv2.aux113 0
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2
      ((map_ne_zero Q.1).2 fun e : f = 0 => k (e ▸ isAlgebraic_zero)))] at hQ
    refine (hQ.not_ge ((hf Q).trans ?_)).elim
    rw [← exp_zero, exp_le_exp]
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q

theorem aux29 (h : DefEqEq K t) (D : impVariableDef K F) (P : fn3 K F) [FiniteDimensional K (eqGtEq4 (D - pointOf P))] :
    FiniteDimensional K (eqGtEq4 D) ∧ finrankVariableDef D ≤ finrankVariableDef (D - pointOf P) + 1 := by
  obtain ⟨l, -, hl⟩ := h.lead D P
  let e : LinearMap.ker l →ₗ[K] eqGtEq4 (D - pointOf P) :=
    ((eqGtEq4 D).subtype ∘ₗ (LinearMap.ker l).subtype).codRestrict _ fun f => (hl _).1 f.2
  have h9 : Function.Injective e := fun f g k =>
    Subtype.ext (Subtype.ext (congrArg (fun x : eqGtEq4 (D - pointOf P) => (x : F)) k))
  have := Module.Finite.of_injective e h9
  have := Module.Finite.equiv l.quotKerEquivRange.symm
  have : FiniteDimensional K (eqGtEq4 D) := Module.Finite.of_submodule_quotient (LinearMap.ker l)
  refine ⟨this, ?_⟩
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_le_finrank_of_injective h9
  have h3 := (LinearMap.range l).finrank_le
  rw [finrank_self] at h3
  unfold finrankVariableDef
  omega

theorem fn143 (h : DefEqEq K t) {E : impVariableDef K F} (hE : 0 ≤ E) : ∀ D : impVariableDef K F, FiniteDimensional K (eqGtEq4 (D - E)) →
    FiniteDimensional K (eqGtEq4 D) ∧ (finrankVariableDef D : ℤ) ≤ finrankVariableDef (D - E) + E.degree := by
  refine indic (p := fun E : impVariableDef K F => ∀ D : impVariableDef K F, FiniteDimensional K (eqGtEq4 (D - E)) →
    FiniteDimensional K (eqGtEq4 D) ∧ (finrankVariableDef D : ℤ) ≤ finrankVariableDef (D - E) + E.degree)
    (fun D k => ⟨by rwa [sub_zero] at k, by simp⟩) (fun E P _ ih D k => ?_) hE
  rw [← sub_sub] at k ⊢
  obtain ⟨a, b⟩ := aux29 h (D - E) P
  obtain ⟨c, d⟩ := ih D a
  refine ⟨c, ?_⟩
  rw [map_add, Finsupp.degree_single]
  simp only [pointOf] at b
  omega

theorem aux451 (h : Transcendental K t) {n : ℕ} {b : Fin n → F} (hb : LinearIndependent K⟮t⟯ b)
    (r : ℕ) : LinearIndependent K fun q : Fin r × Fin n => t ^ q.1.1 * b q.2 := by
  have l1 : LinearIndependent K fun k : ℕ => AdjoinSimple.gen K t ^ k :=
    .of_comp K⟮t⟯.val.toLinearMap (by
      have := (basisMonomials K).linearIndependent.map' (aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      rw [show ⇑(aeval t).toLinearMap ∘ ⇑(basisMonomials K) = fun k => t ^ k from
        funext fun k => by simp [aeval_monomial]] at this
      exact this)
  exact linearIndependent_smul (l1.comp _ (Fin.val_injective (n := r))) hb

theorem le72 {ι : Type} [Fintype ι] {s : ι → F} (h : LinearIndependent K s) {D : impVariableDef K F}
    [FiniteDimensional K (eqGtEq4 D)] (m : ∀ i, s i ∈ eqGtEq4 D) : Fintype.card ι ≤ finrankVariableDef D :=
  (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : eqGtEq4 D)) (eqGtEq4 D).subtype
    h).fintype_card_le_finrank

theorem DefEqEq.oneEq3 (h : DefEqEq K t) {f : F} (hf : f ≠ 0) : ∃ D : impVariableDef K F, OneEqExp f D := by
  have k : (Function.support fun v : fn3 K F => -log (v.1 f)).Finite := by
    rcases exists_eq_algebraMap_or K f with ⟨a, rfl⟩ | k
    · refine Set.finite_empty.subset fun v fn94 => fn94 ?_
      simp [v.2.2 a fun e => hf (by simp [e])]
    · refine ((abs_one_lt_one (h.defEq2 k)).union (abs_one_lt_one (h.defEq2 k).inv2)).subset fun v fn94 => ?_
      have : v.1 f ≠ 1 := fun e => fn94 (by simp [e])
      refine this.lt_or_gt.imp id fun e => ?_
      show v.1 f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ e
  refine ⟨Finsupp.ofSupportFinite _ k, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, neg_neg, exp_log ((map_ne_zero v.1).2 hf)]

theorem ExpEqMax.zero_le29 {H : impVariableDef K F} (hH : ExpEqMax t H) : 0 ≤ H := fun v =>
  exp_le_exp.1 ((le_max_left _ _).trans (hH v).ge)

theorem DefEqEq.finiteDimensional_eqGt (h : DefEqEq K t) (D : impVariableDef K F) : FiniteDimensional K (eqGtEq4 D) := by
  obtain ⟨P, -⟩ := h.aux113 0
  refine (fn143 h (E := (D + pointOf P) ⊔ 0) le_sup_right D ?_).1
  have : eqGtEq4 (D - (D + pointOf P) ⊔ 0) ≤ ⊥ := eqGt_sub_pointOf_eq h P ▸ eqGt_le_eqGt3 (by
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact le_sup_left)
  rw [le_bot_iff.1 this]
  infer_instance

theorem DefEqEq.finrankVariable_le_finrankVariable_sub_add (h : DefEqEq K t) (D : impVariableDef K F) {E : impVariableDef K F} (hE : 0 ≤ E) :
    (finrankVariableDef D : ℤ) ≤ finrankVariableDef (D - E) + E.degree := (fn143 h hE D (h.finiteDimensional_eqGt _)).2

theorem DefEqEq.finrankVariable_sub_pointOf_le_finrankVariable (h : DefEqEq K t) (D : impVariableDef K F) (P : fn3 K F) :
    finrankVariableDef (D - pointOf P) ≤ finrankVariableDef D ∧ finrankVariableDef D ≤ finrankVariableDef (D - pointOf P) + 1 := by
  have := h.finiteDimensional_eqGt D
  have := h.finiteDimensional_eqGt (D - pointOf P)
  exact ⟨Submodule.finrank_mono (eqGt_le_eqGt3 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))),
    (aux29 h D P).2⟩

theorem DefEqEq.degree_eq_finrank (h : DefEqEq K t) {H : impVariableDef K F} (hH : ExpEqMax t H) :
    H.degree = finrank K⟮t⟯ F := by
  classical
  have := h.fin
  refine le_antisymm ?_ ?_
  · rw [← finrank_eq_finrank (inv_mem (mem_adjoin_simple_self K t))
      (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))]
    refine degree_le_finrank h.inv2 hH.zero_le29 fun P hP => ?_
    rcases max_choice 1 (P.1 t) with e | e
    · exact (Finsupp.mem_support_iff.1 hP (exp_eq_one.1 ((hH P).trans e))).elim
    · rw [map_inv₀, exp_neg, hH P, e]
  let b := finBasis K⟮t⟯ F
  choose D hD using fun i => h.oneEq3 (b.ne_zero i)
  obtain ⟨C, C0, hC⟩ : ∃ C : impVariableDef K F, 0 ≤ C ∧ ∀ i, b i ∈ eqGtEq4 C :=
    ⟨∑ i, -D i ⊔ 0, Finset.sum_nonneg fun _ _ => le_sup_right, fun i => eqGt_le_eqGt3
      (le_sup_left.trans (Finset.single_le_sum (f := fun i => -D i ⊔ 0)
        (fun _ _ => le_sup_right) (Finset.mem_univ i))) (mem_eqGt_iff_one.2 fun v => (hD i v).le)⟩
  obtain ⟨P, -⟩ := h.aux113 0
  have key : ∀ r : ℕ, ((r + 1) * finrank K⟮t⟯ F : ℤ) ≤ r * H.degree + C.degree + 1 := fun r => by
    have := h.finiteDimensional_eqGt (r • H + C)
    have addOneMulAddField := le72 (aux451 h.tr b.linearIndependent (r + 1)) (D := r • H + C) fun q =>
      mul_mem_eqGt_add (mem_eqGt_iff_one.2 fun v => by
        rw [map_pow, Finsupp.smul_apply, exp_nsmul, hH v]
        exact (pow_le_pow_left' (le_max_right _ _) _).trans
          (pow_le_pow_right' (le_max_left _ _) (Nat.lt_succ_iff.1 q.1.2))) (hC _)
    have mulLogAddOneMul := h.finrankVariable_le_finrankVariable_sub_add (r • H + C) (E := r • H + C + pointOf P)
      (add_nonneg (add_nonneg (nsmul_nonneg hH.zero_le29 r) C0) (Finsupp.single_nonneg.2 zero_le_one))
    rw [sub_add_cancel_left, finrankVariableDef.eq_1 (-_), eqGt_sub_pointOf_eq h P] at mulLogAddOneMul
    simp only [Fintype.card_prod, Fintype.card_fin] at addOneMulAddField
    simp only [finrank_bot, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul] at mulLogAddOneMul
    zify at addOneMulAddField
    omega
  by_contra! e
  have h6 := key (C.degree + 1).toNat
  have h8 := zero_le36 C0
  have x3 := zero_le36 hH.zero_le29
  rw [Int.toNat_of_nonneg (by omega)] at h6
  have field103 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 e) (by omega : 0 ≤ C.degree + 1 + 1)
  linarith

theorem DefEqEq.degree_eq_zero (h : DefEqEq K t) {f : F} {D : impVariableDef K F} (hD : OneEqExp f D) : D.degree = 0 := by
  rcases exists_eq_algebraMap_or K f with ⟨a, rfl⟩ | k
  · rw [show D = 0 from Finsupp.ext fun v => by
      simpa [v.2.2 a fun e => ne_zero7 h hD (by simp [e])] using (hD v).symm, map_zero]
  have h1 := (h.defEq2 k).degree_eq_finrank (expEq_sub_zero hD)
  have h2 := (h.defEq2 k).inv2.degree_eq_finrank (expEq_sub_zero (oneEq_inv_sub hD))
  rw [finrank_eq_finrank (inv_mem (mem_adjoin_simple_self K f))
    (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)), ← h1] at h2
  rw [show D = - -D ⊔ 0 - -D ⊔ 0 from Finsupp.ext fun v => by simp, map_sub, h2, sub_self]

theorem DefEqEq.eqGt_eq_bot (h : DefEqEq K t) {D : impVariableDef K F} (hD : D.degree < 0) : eqGtEq4 D = ⊥ := by
  refine eq_bot_iff.2 fun f hf => by_contra fun e => ?_
  obtain ⟨E, hE⟩ := h.oneEq3 (f := f) e
  have := zero_le36 (D := D + E) fun v => by
    have := mem_eqGt_iff_one.1 hf v
    rw [hE v, exp_le_exp] at this
    simp
    omega
  rw [map_add, h.degree_eq_zero hE] at this
  omega

theorem DefEqEq.finrankVariable_le_degree_add_one (h : DefEqEq K t) {D : impVariableDef K F} (hD : -1 ≤ D.degree) : (finrankVariableDef D : ℤ) ≤ D.degree + 1 := by
  obtain ⟨P, -⟩ := h.aux113 0
  have := h.finrankVariable_le_finrankVariable_sub_add D (E := Finsupp.single P (D.degree + 1))
    (Finsupp.single_nonneg.2 (by omega))
  rw [finrankVariableDef.eq_1 (D - _), h.eqGt_eq_bot (by simp)] at this
  simpa using this

theorem eqGt_sub_eq_eqGt {f : F} (hf : f ≠ 0) {D : impVariableDef K F} (hD : OneEqExp f D) (E : impVariableDef K F) :
    eqGtEq4 (E - D) = (eqGtEq4 E).map (LinearMap.mulLeft K f) := by
  ext g
  refine ⟨fun h => ⟨f⁻¹ * g, ?_, mul_inv_cancel_left₀ hf g⟩, ?_⟩
  · simpa using mul_mem_eqGt_add (mem_eqGt_iff_one.2 fun v => (oneEq_inv_sub hD v).le : f⁻¹ ∈ eqGtEq4 (- -D)) h
  · rintro ⟨g, h, rfl⟩
    rw [sub_eq_neg_add]
    exact mul_mem_eqGt_add (mem_eqGt_iff_one.2 fun v => (hD v).le) h

theorem eq_sum_single_one_of_exists_fin {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := by
  obtain ⟨M, y, rfl⟩ : ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1 :=
    indic (p := fun D : X →₀ ℤ => ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1)
      ⟨0, Fin.elim0, rfl⟩ (fun E P _ ⟨M, y, e⟩ =>
        ⟨M + 1, Fin.cons P y, by simp [Fin.sum_univ_succ, e, add_comm]⟩) hD
  obtain rfl : M = N := by simpa using hN
  exact ⟨y, rfl⟩

theorem defEq_sub_algebraMap (h : DefEqEq K t) (a : K) : DefEqEq K (t - algebraMap K F a) :=
  h.defEq2 fun e => h.tr (by simpa using e.add (isAlgebraic_algebraMap a))

theorem DefEqEq.abs6 (h : DefEqEq K t) {S : Set K} (hS : S.Finite) :
    {P : fn3 K F | P.ev t ∈ S}.Finite := by
  refine ((abs_one_lt_one h.inv2).union (hS.biUnion fun a _ => abs_one_lt_one (defEq_sub_algebraMap h a))).subset
    fun P hP => ?_
  rcases lt_or_ge 1 (P.1 t) with e | e
  · refine Or.inl (?_ : P.1 t⁻¹ < 1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ e
  · exact Or.inr (Set.mem_biUnion hP (h.one_sub_algebraMap_lt_one P e))

end NS287.V.NSDefEqEq

end
