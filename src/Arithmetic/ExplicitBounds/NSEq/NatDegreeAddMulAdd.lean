import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

noncomputable section
namespace ExplicitBounds2.NSEq.FinImpStructAddOne
open MvPolynomial

def eq_gt {s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFinAbbrev (s + 1)) : Polynomial (mvPolynomialFinAbbrev s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
    Fin (s + 1) → mvPolynomialFinAbbrev (s + 1)) P)

def fn31 {s : ℕ} (e : Fin s → ℕ) : mvPolynomialFinAbbrev (s + 1) →+* Polynomial (mvPolynomialFinAbbrev s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
      Fin (s + 1) → mvPolynomialFinAbbrev (s + 1))).toRingHom

theorem eq_eqGt2 {s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFinAbbrev (s + 1)) : fn31 e P = eq_gt e P :=
  rfl

theorem finSuccEquiv_eq {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem eqGt_eq6 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : eq_gt e (C c) = Polynomial.C (C c) := by
  rw [eq_gt, aeval_C, MvPolynomial.algebraMap_eq, finSuccEquiv_eq]

theorem eqGt_zero_eq {s : ℕ} (e : Fin s → ℕ) : eq_gt e (X 0) = Polynomial.X := by
  rw [eq_gt, aeval_X, Fin.cases_zero, finSuccEquiv_X_zero]

theorem eqGt_succ_eq_add {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    eq_gt e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [eq_gt, aeval_X, Fin.cases_succ, map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    finSuccEquiv_eq]

theorem eqGt_natDegree_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (eq_gt e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [eqGt_zero_eq]
    exact Polynomial.natDegree_X_le
  · rw [eqGt_succ_eq_add, add_comm]
    exact Polynomial.natDegree_linear_le

theorem eqGt_zero_coeff_one {s : ℕ} (e : Fin s → ℕ) : (eq_gt e (X 0)).coeff 1 = 1 := by
  rw [eqGt_zero_eq, Polynomial.coeff_X_one]

theorem eqGt_succ_coeff_one {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (eq_gt e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  simp [eqGt_succ_eq_add]

theorem eqGt_eq_sum_mem {s : ℕ} (e : Fin s → ℕ) (H : mvPolynomialFinAbbrev (s + 1)) :
    eq_gt e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, eq_gt e (X j) ^ a j := by
  rw [← eq_eqGt2]
  conv_lhs => rw [H.as_sum]
  simp only [map_sum, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_prod, map_pow]
  simp only [eq_eqGt2, eqGt_eq6]

theorem prod_mem_pow_natDegree {R ι : Type} [CommRing R] (S : Finset ι)
    (g : ι → Polynomial R) (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    simpa using congrArg (· * _) (Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j))

theorem prod_eqGt_coeff_one {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (eq_gt e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  simp [Fin.prod_univ_succ, eqGt_zero_coeff_one, eqGt_succ_coeff_one]

theorem sum_eq_gt_eq {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_succ, Finsupp.tail_apply]

def sumMemFilter {s : ℕ} (H : mvPolynomialFinAbbrev (s + 1)) : mvPolynomialFinAbbrev s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree),
    monomial (Finsupp.tail a) (H.coeff a)

theorem eval_eq_gt_monomial {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.tail_apply]

theorem eqGt_natDegree_le_totalDegree {s : ℕ} (e : Fin s → ℕ) (H : mvPolynomialFinAbbrev (s + 1)) :
    (eq_gt e H).natDegree ≤ H.totalDegree ∧
      (eq_gt e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (sumMemFilter H)) := by
  classical
  have key (a : Fin (s + 1) →₀ ℕ) : (∏ j, eq_gt e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, eq_gt e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := by
    obtain ⟨h1, h2⟩ := prod_mem_pow_natDegree Finset.univ (fun j => eq_gt e (X j)) a
      (eqGt_natDegree_le_one e)
    exact ⟨h1, h2.trans (prod_eqGt_coeff_one e a)⟩
  have hsum (a : Fin (s + 1) →₀ ℕ) : (a.sum fun _ k => k) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle (a) (ha : a ∈ H.support) : ∑ j, a j ≤ H.totalDegree :=
    (hsum a).symm.le.trans (le_totalDegree ha)
  rw [eqGt_eq_sum_mem]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, sumMemFilter, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_eq_gt_monomial, map_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key a).1.trans_lt
      ((hle a ha).lt_of_ne (by rwa [hsum a] at h))), mul_zero]

theorem sumMem_totalDegree_le_totalDegree {s : ℕ} (H : mvPolynomialFinAbbrev (s + 1)) :
    (sumMemFilter H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (monomial_totalDegree_le_sum _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := sum_eq_gt_eq a
  omega

theorem sumMem_ne_zero {s : ℕ} (H : mvPolynomialFinAbbrev (s + 1)) (hH : H ≠ 0) : sumMemFilter H ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.2 hH)
    fun a => a.sum fun _ k => k
  have hcoeff : (sumMemFilter H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [sumMemFilter, coeff_sum, Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [coeff_monomial, ite_eq_right_iff]
      intro ht
      have h1 := sum_eq_gt_eq b
      have h2 := sum_eq_gt_eq a₀
      have hb' := (Finset.mem_filter.1 hb).2
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by rw [totalDegree] at hb'; omega
      exact (hba (by rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht])).elim
    · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hsup.symm⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem le_totalDegree_and_ne {s : ℕ} (H : mvPolynomialFinAbbrev (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧
    (eq_gt e H).leadingCoeff = C h₀ := by
  classical
  set D := H.totalDegree
  obtain ⟨x, hxS, h6⟩ : ∃ x : Fin s → ℤ,
      (∀ i, x i ∈ (Finset.range (D + 1)).image fun k : ℕ => (k : ℤ)) ∧
        eval x (sumMemFilter H) ≠ 0 := by
    by_contra! hcon
    refine sumMem_ne_zero H hH (eq_zero_of_eval_zero_at_prod_finset _ _ (fun i => ?_) hcon)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ i).trans (sumMem_totalDegree_le_totalDegree H)
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  obtain rfl : x = fun i => (k i : ℤ) := funext fun i => (hkx i).symm
  obtain ⟨h1, h2⟩ := eqGt_natDegree_le_totalDegree k H
  have hc : (eq_gt k H).coeff D ≠ 0 := by
    rw [h2]
    exact fun h => h6 (C_injective (Fin s) ℤ (by rw [h, map_zero]))
  refine ⟨k, _, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), h6, ?_⟩
  rw [Polynomial.leadingCoeff, le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc), h2]

theorem eqGt_eval₂_aeval_eq {s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFinAbbrev (s + 1)) (t : Fin (s + 1) → ℚ) :
    (eq_gt e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom
      (t 0)).comp (fn31 e) = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [eq_eqGt2, eqGt_zero_eq]
    · simp [eq_eqGt2, eqGt_succ_eq_add]
  exact RingHom.congr_fun h P

theorem aeval_totalDegree_le_totalDegree {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem pred_finSuccEquiv_coeff {X b s : ℕ} {f : mvPolynomialFinAbbrev (s + 1)} (hf : Pred11 X b f) (k : ℕ) :
    Pred11 X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) :=
      fun m m' h => by simpa using congrArg Finsupp.tail h
    calc sumMemSupportCoeffNatAbs ((finSuccEquiv ℤ s f).coeff k)
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩,
            (f.coeff m).natAbs := by
          simp [sumMemSupportCoeffNatAbs, Finset.sum_map, finSuccEquiv_coeff_coeff]
      _ ≤ sumMemSupportCoeffNatAbs f := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rwa [mem_support_iff, finSuccEquiv_coeff_coeff, ← mem_support_iff] at hm'

theorem cases_zero_eq_gt {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j :
      mvPolynomialFinAbbrev (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (totalDegree_X _).le
  · refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (monomial_totalDegree_le_sum _ _).trans (by simp)

theorem pred_add_one_cases {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b)
    (j : Fin (s + 1)) :
    Pred11 X (b + 1) (Fin.cases (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j : mvPolynomialFinAbbrev (s + 1)) := by
  refine ⟨(cases_zero_eq_gt e j).trans (by omega), ?_⟩
  have x2 := le_pow18 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · change ExplicitBounds2.sumMemSupportCoeffNatAbs (MvPolynomial.X 0 : mvPolynomialFinAbbrev (s + 1)) ≤ _
    rw [ExplicitBounds2.sumMem_mvPolynomial_eq_one]
    omega
  · simp only [Fin.cases_succ]
    refine (ExplicitBounds2.sumMem_add_le_sumMem_add_sumMem2 _ _).trans ?_
    rw [ExplicitBounds2.sumMem_mvPolynomial_eq_one, C_mul_X_eq_monomial, ExplicitBounds2.sumMem_monomial_eq_natAbs, Int.natAbs_natCast]
    have := he i
    omega

theorem natDegree_add_mul_add (hSC : MvPolynomialLeImpPredImp) {X b s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFinAbbrev (s + 1))
    (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (hP : Pred11 X b P) :
    NatDegreeLeAndPredCoeff X (b + b * (b + 1)) (eq_gt e P) ∧ (eq_gt e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP
    (pred_add_one_cases e hX he)
  have h6 : (eq_gt e P).natDegree ≤ b := by
    rw [eq_gt, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((aeval_totalDegree_le_totalDegree _ (cases_zero_eq_gt e) P).trans hP.1)
  exact ⟨⟨h6.trans (Nat.le_add_right _ _), pred_finSuccEquiv_coeff hsub⟩, h6⟩

end ExplicitBounds2.NSEq.FinImpStructAddOne
