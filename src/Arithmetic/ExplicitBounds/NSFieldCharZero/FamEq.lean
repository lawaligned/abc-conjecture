import Arithmetic.ExplicitBounds.NSFieldCharZero.FamEqElimAbs

section

noncomputable section
namespace ExplicitBounds2.NSFieldCharZero2.NSFamEqElim.NSEqAbsNorm

private lemma factorization_eq_zero {m p : ℕ} (h : p ∉ m.primeFactors) :
    m.factorization p = 0 :=
  Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])

private lemma sum_mem_factorization_mul {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact (Finset.sum_subset hS fun p _ hp => by simp [factorization_eq_zero hp]).symm

private lemma log_elimAbs_some_eq (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log (elimAbsEq (some q) x) =
      ((x.den.factorization q : ℝ) - (x.num.natAbs.factorization q : ℝ)) * Real.log (q : ℕ) := by
  have hq : (q : ℕ).Prime := q.2
  simp only [elimAbsEq, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat_def, Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  simp only [padicValInt]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

end ExplicitBounds2.NSFieldCharZero2.NSFamEqElim.NSEqAbsNorm

namespace ExplicitBounds2.NSFieldCharZero2.NSFamEqElim
open NSEqAbsNorm

theorem famEq : FamEqElimAbs := by
  refine ⟨fun w x => ?_, fun q => ?_, fun x hx => ?_⟩
  · cases w with
    | none => simp [fam, elimAbsEq]
    | some q => simp [fam, elimAbsEq]
  · haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    intro a b
    simp only [fam, Option.elim, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  · set n := x.num.natAbs with h6
    set d := x.den with h8
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
    have hd : d ≠ 0 := x.den_nz
    have hnd : n * d ≠ 0 := mul_ne_zero hn hd
    set S := (n * d).primeFactors with x2
    set T : Finset Nat.Primes := S.subtype Nat.Prime with h9
    have hnS : n.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right n d) hnd
    have h10 : d.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left d n) hnd
    set g : ℕ → ℝ := fun p => ((d.factorization p : ℝ) - (n.factorization p : ℝ)) * Real.log
        p with h11
    have hsome : ∀ q : Nat.Primes, Real.log (elimAbsEq (some q) x) = g q := fun q => log_elimAbs_some_eq q hx
    have h14 : Real.log (elimAbsEq none x) = Real.log n - Real.log d := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      have hnum : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hx)
      have hden : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
      have habs : (n : ℝ) = |(x.num : ℝ)| := by
        rw [h6, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simp only [elimAbsEq, Option.elim, Real.log_abs]
      rw [hcast, Real.log_div hnum hden, habs, Real.log_abs]
    have h15 : ∀ h : ℕ → ℝ, ∑ q ∈ T, h q = ∑ p ∈ S, h p := fun h => by
      rw [h9]
      exact Finset.sum_subtype_of_mem h fun p hp => Nat.prime_of_mem_primeFactors hp
    have h16 : ∀ p ∉ S, g p = 0 := fun p hp => by
      simp [h11, factorization_eq_zero (fun h => hp (hnS h)),
        factorization_eq_zero (fun h => hp (h10 h))]
    have hsupp : (Function.support fun w => Real.log (elimAbsEq w x)) ⊆ ↑(Finset.insertNone T) := by
      intro w hw
      cases w with
      | none => simp
      | some q =>
        rw [Finset.mem_coe, Finset.some_mem_insertNone, h9]
        exact Finset.mem_subtype.mpr (by_contra fun h => hw ((hsome q).trans (h16 q h)))
    have h17 : (Function.support fun w => |Real.log (elimAbsEq w x)|) ⊆ ↑(Finset.insertNone T) :=
        fun w hw =>
      hsupp (by simpa [Function.mem_support] using hw)
    refine ⟨(Finset.insertNone T).finite_toSet.subset hsupp, ?_, ?_⟩
    · rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insertNone, h14]
      simp_rw [hsome]
      rw [h15 g, h11]
      simp only [sub_mul, Finset.sum_sub_distrib, sum_mem_factorization_mul hnS,
          sum_mem_factorization_mul h10]
      ring
    · rw [finsum_eq_sum_of_support_subset _ h17, Finset.sum_insertNone, h14]
      simp_rw [hsome]
      rw [h15 fun p => |g p|]
      have hbound : ∑ p ∈ S, |g p| ≤ Real.log d + Real.log n := by
        rw [← sum_mem_factorization_mul h10, ← sum_mem_factorization_mul hnS,
            ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hL : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have ha : (0 : ℝ) ≤ d.factorization p := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
        rw [h11, abs_mul, abs_of_nonneg hL, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hL
      have h18 : AbcStatement2.ht x = Real.log (max (n : ℝ) (d : ℝ)) := by
        rw [h6, h8, AbcStatement2.ht, Module.finrank_self, Nat.cast_one, div_one,
          Rat.logHeight₁_eq_log_max, Nat.cast_max]
      have hn1 : Real.log n ≤ AbcStatement2.ht x := by
        rw [h18]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (le_max_left _ _)
      have h19 : Real.log d ≤ AbcStatement2.ht x := by
        rw [h18]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (le_max_right _ _)
      rcases abs_cases (Real.log n - Real.log d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end ExplicitBounds2.NSFieldCharZero2.NSFamEqElim
