module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtNrm

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
namespace ImpImp5

theorem mem_iff_mem_primeFactors {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ fn191 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem eq274 (ℓ : Nat.Primes) : fn191 ℓ = {ℓ} := by
  ext x2
  rw [mem_iff_mem_primeFactors, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem sum_mem_log_eq {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ fn191 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem squarefree_prod_mem {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

abbrev factorizationGeZero (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.impDefSumMem :=
  fun i ℓ => (S.A.pl ℓ).eq55 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_sumMem_factorizationGe_filter {u : ℕ → ℕ} (h : (fn3.fin u).IsValid R) {x z : S.X} {y y'} (hy : S.Struct41 y x.1)
    (hy' : S.Struct41 y' z.1) : Tendsto (S.sumMemLog u (S.factorizationGeZero u y) (S.factorizationGeZero u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.fam (.fin u)).ν x) ((S.fam (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.surjExists_fam_fin_pointOf h).structOneImp x y hy
  obtain ⟨b', e'⟩ := (S.surjExists_fam_fin_pointOf h).structOneImp z y' hy'
  rw [e, e']
  exact (S.surjExists_fam_fin_pointOf h).field150 _ _ b b'

theorem sumMem_factorizationGe_eq_sum {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.sumMemLog u (S.factorizationGeZero u y) (S.factorizationGeZero u y') i =
      (∑ ℓ ∈ fn191 (u i), Real.log ℓ * dist ((S.A.pl ℓ).eq55 (y i)) ((S.A.pl ℓ).eq55 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [sumMemLog]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationGeZero, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (mem_iff_mem_primeFactors.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem sumMem_factorizationGe_le_sumMem {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h6 : Nat.Primes} (hP : P i = h6) (h8 : ∀ ℓ ∈ fn191 (u i),
      dist ((S.A.pl ℓ).eq55 (y i)) ((S.A.pl ℓ).eq55 (y' i)) ≤ dist ((S.A.pl h6).eq55 (y i)) ((S.A.pl h6).eq55 (y' i))) :
    S.sumMemLog u (S.factorizationGeZero u y) (S.factorizationGeZero u y') i ≤ S.sumMemLog P (S.factorizationGeZero P y) (S.factorizationGeZero P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log h6 := Real.log_pos (by exact_mod_cast h6.2.one_lt)
  rw [S.sumMem_factorizationGe_eq_sum h, S.sumMem_factorizationGe_eq_sum (hP ▸ h6.2.squarefree), hP, eq274, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_mem_log_eq h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h8 ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem fin_eq_gt_isValid {u : ℕ → ℕ} (h : (fn3.fin u).IsValid R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ fn191 (u i)) : (fn3.fin fun i => (ℓ i : ℕ)).IsValid R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [fn3.u, fn274, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (mem_iff_mem_primeFactors.1 mem)

theorem filter_mem_primeFactors_and {u : ℕ → ℕ} (h : (fn3.fin u).IsValid R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.fam (.fin u)).ν x) ((S.fam (.fin u)).ν z) ≤
        dist ((S.fam (.fin P)).ν x) ((S.fam (.fin P)).ν z) := by
  have pick : ∀ i, ∃ h6 : Nat.Primes, 2 ≤ u i → h6 ∈ fn191 (u i) ∧ ∀ ℓ ∈ fn191 (u i),
      dist ((S.A.pl ℓ).eq55 (S.rep x i)) ((S.A.pl ℓ).eq55 (S.rep z i)) ≤
        dist ((S.A.pl h6).eq55 (S.rep x i)) ((S.A.pl h6).eq55 (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨h6, h₀⟩ := (fn191 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).eq55 (S.rep x i)) ((S.A.pl ℓ).eq55 (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, mem_iff_mem_primeFactors.2 hp⟩
      exact ⟨h6, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ fn191 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => mem_iff_mem_primeFactors.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_sumMem_factorizationGe_filter h (S.struct_rep_one x) (S.struct_rep_one z))
    (S.tendsto_sumMem_factorizationGe_filter (fin_eq_gt_isValid h mem) (S.struct_rep_one x) (S.struct_rep_one z)) ?_)
  exact h.1.mono fun i hi => S.sumMem_factorizationGe_le_sumMem (sq i) hi rfl (hℓ i hi).2

end ImpImp5
end CoreLib.NSAbsFinEq
