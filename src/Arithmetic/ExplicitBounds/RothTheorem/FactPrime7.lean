import Arithmetic.ExplicitBounds.RothTheorem.AbsWdegOneEqDef
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem finrank_restrictSupport_eq_ncard2 {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def zeroOneTheorem (n : ℕ) (u : VarT (fun _ : Unit => n)) : VarT (defMapAlgebraFact n) := ⟨(0, u.1.2), u.2⟩

theorem injective_zeroOne (n : ℕ) : Function.Injective (zeroOneTheorem n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.2) h
  subst this
  rfl

theorem genPt_defMap_zero_coeff {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : VarT (fun _ : Unit => n)) :
    (genPt p (defMapAlgebraFact n) K 0).coeff u.1.2 = X (zeroOneTheorem n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : Alg K (defMapAlgebraFact n)) else 0) = _
  exact dif_pos u.2

theorem monomial_one_mem_spanWt {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : Mon (defMapAlgebraFact n)) (ha : t ≤ wdeg p eqZeroOneZeroDef a) :
    monomial a (1 : K) ∈ spanWtGEUnit p K (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) K 0) t := by
  classical
  set b : Mon (fun _ : Unit => n) :=
    Finsupp.comapDomain (zeroOneTheorem n) a (fun _ _ _ _ h => injective_zeroOne n h) with m2
  set m : Mon (defMapAlgebraFact n) := Finsupp.mapDomain (zeroOneTheorem n) b with h9
  have hm : ∀ u, m (zeroOneTheorem n u) = a (zeroOneTheorem n u) := fun u => by
    rw [h9]
    have h1 : Finsupp.mapDomain (zeroOneTheorem n) b (zeroOneTheorem n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (injective_zeroOne n) b u
    rw [h1, m2]
    rfl
  have hrange : ∀ v : VarT (defMapAlgebraFact n), v.1.1 = 0 → ∃ u, zeroOneTheorem n u = v := fun v fn94 =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext fn94.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases fn94 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v fn94
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (zeroOneTheorem n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact fn94 rfl)
      rw [h9, h0]
      exact Nat.zero_le _
  have h10 : wdeg p eqZeroOneZeroDef m = wdeg p 1 b := by
    rw [h9]
    simp only [wdeg, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : VarT (defMapAlgebraFact n)) (c : ℕ) => c • (eqZeroOneZeroDef i.1.1 * varWt p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [eqZeroOneZeroDef, zeroOneTheorem, varWt, defMapAlgebraFact])
  have h11 : wdeg p eqZeroOneZeroDef (a - m) = 0 := by
    simp only [wdeg, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases fn94 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v fn94
      simp [hm u]
    · simp [eqZeroOneZeroDef, fn94]
  have hb : t ≤ wdeg p 1 b := by
    have h14 : wdeg p eqZeroOneZeroDef ((a - m) + m) = wdeg p eqZeroOneZeroDef (a - m) + wdeg p eqZeroOneZeroDef m := by
      simp only [wdeg, map_add]
    rw [tsub_add_cancel_of_le hle] at h14
    linarith
  have hgen : monomial m (1 : K) ∈ spanWtGEUnit p K (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [wtGE, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, h9, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (genPt_defMap_zero_coeff u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem mem_spanWt_defMap_genPt {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : Alg K (defMapAlgebraFact n)) (hQ : ∀ a ∈ Q.support, t ≤ wdeg p eqZeroOneZeroDef a) :
    Q ∈ spanWtGEUnit p K (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (monomial_one_mem_spanWt (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem ne_zero_and_mem_wtEq_defMap_one {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → Alg K (defMapAlgebraFact n) →ₐ[K] Alg K (defMapAlgebraFact n)) (l : Fin d → WittVector p (Alg K (defMapAlgebraFact n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (h6 : ∀ i (Q : Alg K (defMapAlgebraFact n)), Q ∈ wtEq p (defMapAlgebraFact n) K 1 e → σ i Q ∈ wtEq p (defMapAlgebraFact n) K 1 e)
    (h8 : ∀ i (Q : Alg K (defMapAlgebraFact n)), Q ∈ spanWtGEUnit p K (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) K 0) ν →
      σ i Q ∈ spanWtGEUnit p K (defMapAlgebraFact n) n (l i) ν)
    (h : d * (absWdegOne p n e ν).ncard < (absWdegOneEqDef p n e).ncard) :
    ∃ Q : Alg K (defMapAlgebraFact n), Q ≠ 0 ∧ Q ∈ wtEq p (defMapAlgebraFact n) K 1 e ∧ ∀ i, Q ∈ spanWtGEUnit p K (defMapAlgebraFact n) n
        (l i) ν := by
  classical
  have hfin : (absWdegOneEqDef p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(absWdegOneEqDef p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(wtEq p (defMapAlgebraFact n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (absWdegOneEqDef p n e))
  have hWr : Module.finrank K ↥(wtEq p (defMapAlgebraFact n) K 1 e) = (absWdegOneEqDef p n e).ncard :=
    finrank_restrictSupport_eq_ncard2 (absWdegOneEqDef p n e)
  have hcard : (absWdegOneEqDef p n e \ absWdegOne p n e ν).ncard + (absWdegOne p n e ν).ncard =
      (absWdegOneEqDef p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have h9 : restrictSupport K (absWdegOneEqDef p n e \ absWdegOne p n e ν) ≤ wtEq p (defMapAlgebraFact n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (Mon (defMapAlgebraFact n))) ⊆ absWdegOneEqDef p n e \ absWdegOne p n e ν := hQ
    exact (show (↑Q.support : Set (Mon (defMapAlgebraFact n))) ⊆ absWdegOneEqDef p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (Alg K (defMapAlgebraFact n)) := fun i =>
    (restrictSupport K (absWdegOneEqDef p n e \ absWdegOne p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ wtEq p (defMapAlgebraFact n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact h6 i Q (h9 hQ)
  have h10 : ∀ i, Module.finrank K ↥(U i) = (absWdegOneEqDef p n e \ absWdegOne p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_restrictSupport_eq_ncard2 _)
  have h11 : ∀ i, ∀ Q ∈ U i, Q ∈ spanWtGEUnit p K (defMapAlgebraFact n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine h8 i Q (mem_spanWt_defMap_genPt Q fun a ha => ?_)
    have hs : (↑Q.support : Set (Mon (defMapAlgebraFact n))) ⊆ absWdegOneEqDef p n e \ absWdegOne p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(wtEq p (defMapAlgebraFact n) K 1 e) ≤
      Module.finrank K ↥(wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (absWdegOne p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = wtEq p (defMapAlgebraFact n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : wtEq p (defMapAlgebraFact n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(wtEq p (defMapAlgebraFact n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := h10 i
    generalize s.card * (absWdegOne p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have h14 : (wtEq p (defMapAlgebraFact n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (absWdegOne p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, h15⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h14
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, h15, hQ.1, fun i => h11 i Q (hQ.2 i)⟩

theorem factPrime107 (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (absWdegOne p n e ν).ncard < (absWdegOneEqDef p n e).ncard) :
        FactPrimeFinImpWittVector n d e ν := by
  intro p _ α β hprim
  choose σ hinj h6 h8 using fun i => factPrime21 p n (α i) (β i) (hprim i)
  exact ne_zero_and_mem_wtEq_defMap_one σ (fun i => mapAlgebraMapFbar p n (α i) (β i)) hinj
      (fun i Q hQ => h6 i e Q hQ)
    (fun i Q hQ => h8 i ν Q hQ) (h p)

end ExplicitBounds2.RothTheorem2
