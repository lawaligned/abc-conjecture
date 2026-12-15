import Arithmetic.ExplicitBounds.FinsetPrimesMem.FinsetPrimesMem

noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

def GlobalSystemDegreeFnFinsetPrimes36 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.ExistsFinsetPrimesCardLe m q → m ≤ m' → (∀ P ∈ S.fn268, q P → q' P) →
  S.ExistsFinsetPrimesCardLe m' q'

def GlobalSystemDegreeFnFinsetPrimes40 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.ExistsFinsetPrimesCardLe m q → S.ExistsFinsetPrimesCardLe m' q' →
  S.ExistsFinsetPrimesCardLe (m + m') fun P => q P ∧ q' P

def GlobalSystemDegreeFnFinsetPrimesFinsetImp : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.ExistsFinsetPrimesCardLe m (r i)) →
  S.ExistsFinsetPrimesCardLe (s.card * m) fun P => ∀ i ∈ s, r i P

def GlobalSystemDegreeFnFinsetPrimes42 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.ExistsFinsetPrimesCardLe m q → m < S.fn268.card → ∃ P ∈ S.fn268, q P

def GlobalSystemDegreeFnFinsetPrimes43 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.fn268, q P) → S.ExistsFinsetPrimesCardLe 0 q

def GlobalSystemDegreeFnFinsetPrimesPrimesImp : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.ExistsFinsetPrimesCardLe (2 * T / ε) fun P => f P ≤ ε

def GlobalSystemDegreeFnFinsetPrimesNeZero : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.ExistsFinsetPrimesCardLe (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem globalSystem83 : GlobalSystemDegreeFnFinsetPrimes36 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm x2
  exact ⟨B, hB.trans hm, fun P hP h6 => x2 P hP (hq P hP h6)⟩

theorem globalSystem9 : GlobalSystemDegreeFnFinsetPrimes40 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP h6 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at h6
    exact ⟨hq P hP h6.1, hq' P hP h6.2⟩

theorem globalSystem12 : GlobalSystemDegreeFnFinsetPrimesFinsetImp := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP h6 i hi =>
    hr i hi P hP fun hPi => h6 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem globalSystem19 : GlobalSystemDegreeFnFinsetPrimes42 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.fn268.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, h6⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP h6⟩

theorem globalSystem8 : GlobalSystemDegreeFnFinsetPrimes43 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem filter_eq_gt_lt_card_le_mul (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := CoreLib.NSAbsFinEq.ExistsFinsetPrimesCardLe.one_div_le_log P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem globalSystem79 : GlobalSystemDegreeFnFinsetPrimesPrimesImp := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.fn268.filter fun P => ε < f P,
    filter_eq_gt_lt_card_le_mul S.fn268 f hf hε (hT S.fn268),
    fun P hP h6 => not_lt.1 fun h => h6 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem globalSystem38 : GlobalSystemDegreeFnFinsetPrimesNeZero := by
  intro A d n S u T hu x2
  refine ⟨S.fn268.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP h6 => ?_⟩
  · have hc : (S.fn268.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (CoreLib.NSAbsFinEq.ExistsFinsetPrimesCardLe.card_le_mul hu x2)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => h6 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end ExplicitBounds2
