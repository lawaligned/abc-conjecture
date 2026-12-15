import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeDecidableImpFintypeFin

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FintypeDecidableEqFinset
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι : Type}

theorem pderiv_pow_coeff_eq (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) (m : ι →₀ ℕ) :
    ((⇑(pderiv j))^[n] P).coeff m = P.coeff (m + Finsupp.single j n) *
        ((m j + n).descFactorial n : ℕ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have h1 : m + Finsupp.single j 1 + Finsupp.single j n = m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 n]
    have h2 : (m + Finsupp.single j 1 : ι →₀ ℕ) j = m j + 1 := by simp
    rw [h1, h2, Nat.descFactorial_succ, show m j + (n + 1) - n = m j + 1 by omega,
      show m j + 1 + n = m j + (n + 1) by omega]
    push_cast
    ring

theorem add_single_mem_support {j : ι} {P : MvPolynomial ι ℤ} {n : ℕ} {m : ι →₀ ℕ}
    (hm : m ∈ ((⇑(pderiv j))^[n] P).support) : m + Finsupp.single j n ∈ P.support := by
  rw [mem_support_iff, pderiv_pow_coeff_eq] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

theorem pderiv_pow_totalDegree_le (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (add_single_mem_support hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem pderiv_pow_vars_subset (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).vars ⊆ P.vars := by
  classical
  intro i hi
  obtain ⟨d, hd, fn99⟩ := (mem_vars_iff_mem_support i).1 hi
  refine (mem_vars_iff_mem_support i).2 ⟨d + Finsupp.single j n, add_single_mem_support hd, ?_⟩
  rw [Finsupp.mem_support_iff] at fn99 ⊢
  rw [Finsupp.add_apply]
  omega

theorem sum_mem_coeff_add_natAbs (P : MvPolynomial ι ℤ) (c : ι →₀ ℕ) (s : Finset (ι →₀ ℕ))
    (hs : ∀ m ∈ s, m + c ∈ P.support) : ∑ m ∈ s, (P.coeff (m + c)).natAbs ≤ sumMemSupportCoeffNatAbs P := by
  have h : ∑ m ∈ s, (P.coeff (m + c)).natAbs = ∑ a ∈ s.map (addRightEmbedding c),
      (P.coeff a).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [h, sumMemSupportCoeffNatAbs]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ha
  exact hs m hm

theorem sumMem_pderiv_pow_le (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    sumMemSupportCoeffNatAbs ((⇑(pderiv j))^[n] P) ≤ P.totalDegree ^ n * sumMemSupportCoeffNatAbs P := by
  calc sumMemSupportCoeffNatAbs ((⇑(pderiv j))^[n] P)
      = ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
          (P.coeff (m + Finsupp.single j n)).natAbs * (m j + n).descFactorial n := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pderiv_pow_coeff_eq, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs * P.totalDegree ^ n := by
        refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
        have h1 := monomial_le_degreeOf j (add_single_mem_support hm)
        have h2 := degreeOf_le_totalDegree P j
        have h3 : (m + Finsupp.single j n : ι →₀ ℕ) j = m j + n := by simp
        rw [h3] at h1
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) n)
    _ = P.totalDegree ^ n * ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.totalDegree ^ n * sumMemSupportCoeffNatAbs P :=
        Nat.mul_le_mul_left _ (sum_mem_coeff_add_natAbs P _ _ fun _ hm => add_single_mem_support hm)

theorem ne_zero_and_vars [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℤ) (hP : P ≠ 0) (y : ι → ℚ)
    (hy : aeval y ((⇑(pderiv j))^[P.degreeOf j] P) = 0) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.vars ⊆ P.vars.erase j ∧ Q.totalDegree ≤ P.totalDegree ∧
      sumMemSupportCoeffNatAbs Q ≤ sumMemSupportCoeffNatAbs P ∧ aeval y Q = 0 := by
  set K := P.degreeOf j with hK
  set D := (⇑(pderiv j))^[K] P with hD
  have h9 : ∀ m ∈ D.support, m + Finsupp.single j K ∈ P.support :=
      fun m hm => add_single_mem_support hm
  have h10 : ∀ m ∈ D.support, m j = 0 := by
    intro m hm
    have h := monomial_le_degreeOf j (h9 m hm)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  let Q : MvPolynomial ι ℤ := ∑ m ∈ D.support, monomial m (P.coeff (m + Finsupp.single j K))
  have hcoeff : ∀ m, Q.coeff m = if m ∈ D.support then P.coeff (m + Finsupp.single j K) else 0 := by
    intro m
    simp only [Q, coeff_sum, coeff_monomial]
    simp
  have h11 : Q.support ⊆ D.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    exact hm (by simp [h])
  have h14 : D = C ((K.factorial : ℕ) : ℤ) * Q := by
    ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · rw [hD, pderiv_pow_coeff_eq, h10 m hm, zero_add, Nat.descFactorial_self, mul_comm]
    · rw [notMem_support_iff.1 hm, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haK⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun m => m j
    have haj : a j = K := by rw [hK, degreeOf_eq_sup, haK]
    obtain ⟨m, x3⟩ : ∃ m, m + Finsupp.single j K = a :=
      ⟨a - Finsupp.single j K, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 haj.ge)⟩
    have h15 : m ∈ D.support := by
      rw [mem_support_iff, hD, pderiv_pow_coeff_eq, x3]
      refine mul_ne_zero (mem_support_iff.1 ha) ?_
      exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left K (m j))).ne'
    intro hQ
    have h := hcoeff m
    simp only [h15, ↓reduceIte, x3, hQ] at h
    exact mem_support_iff.1 ha (by simpa using h.symm)
  · intro i hi
    obtain ⟨d, hd, fn99⟩ := (mem_vars_iff_mem_support i).1 hi
    have x4 := h11 hd
    refine Finset.mem_erase.2 ⟨?_, pderiv_pow_vars_subset j P K
        ((mem_vars_iff_mem_support i).2 ⟨d, x4, fn99⟩)⟩
    rintro rfl
    exact Finsupp.mem_support_iff.1 fn99 (h10 d x4)
  · refine le_trans ?_ (pderiv_pow_totalDegree_le j P K)
    exact Finset.sup_le fun d hd => le_totalDegree (h11 hd)
  · calc sumMemSupportCoeffNatAbs Q = ∑ m ∈ Q.support, (P.coeff (m + Finsupp.single j K)).natAbs :=
          Finset.sum_congr rfl fun m hm => by simp [hcoeff, h11 hm]
      _ ≤ sumMemSupportCoeffNatAbs P := sum_mem_coeff_add_natAbs P _ _ fun m hm => h9 m (h11 hm)
  · have h := hy
    rw [h14, map_mul, aeval_C] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp [Nat.factorial_ne_zero]

theorem existsMv_comp (X b k : ℕ) (y : ι → ℚ) (t : Fin k ↪ ι) (P : MvPolynomial ι ℤ)
    (hP : P ≠ 0)
    (hd : P.totalDegree ≤ b) (hl : sumMemSupportCoeffNatAbs P ≤ X ^ b) (hy : aeval y P = 0)
    (fn94 : ∀ i ∈ P.vars, i ∈ Set.range t) :
    NSEq.ExistsMvPolynomialFin X b (y ∘ t) := by
  classical
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range P t t.injective fun i hi => fn94 i hi
  refine ⟨q, fun h => hP (by rw [h, map_zero]), ⟨?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sup_le fun d hd' => ?_) hd
    have hmem : d.mapDomain t ∈ (rename t q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain t t.injective]
      exact mem_support_iff.1 hd'
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
  · refine le_trans (le_of_eq ?_) hl
    unfold sumMemSupportCoeffNatAbs
    rw [support_rename_of_injective t.injective,
      Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective t.injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain t t.injective]
  · rwa [aeval_rename] at hy

open Classical in
theorem existsMv_comp_or_exists (X b k : ℕ) (hX : 2 ≤ X) (y : ι → ℚ) (t : Fin k ↪ ι) (n : ℕ) :
    ∀ P : MvPolynomial ι ℤ, (P.vars.filter (· ∉ Set.range t)).card ≤ n → P ≠ 0 → P.totalDegree ≤ b →
      sumMemSupportCoeffNatAbs P ≤ X ^ b → aeval y P = 0 → NSEq.ExistsMvPolynomialFin X b (y ∘ t) ∨ ∃ j ∈ P.vars,
        j ∉ Set.range t ∧ ∃ R : MvPolynomial ι ℤ, NSEq.Pred11 X ((b + 1) ^ 2) R ∧ R.vars ⊆
            P.vars ∧
          aeval y R = 0 ∧ aeval y (pderiv j R) ≠ 0 := by
  induction n with
  | zero =>
    intro P hc hP hd hl hy
    refine Or.inl (existsMv_comp X b k y t P hP hd hl hy fun i hi => ?_)
    by_contra EqOneAndEqOne
    have hmem : i ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨hi, EqOneAndEqOne⟩
    have h := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro P hc hP hd hl hy
    by_cases h9 : ∀ i ∈ P.vars, i ∈ Set.range t
    · exact Or.inl (existsMv_comp X b k y t P hP hd hl hy h9)
    push Not at h9
    obtain ⟨j, x3, h6⟩ := h9
    have h10 : P.degreeOf j ≤ b := (degreeOf_le_totalDegree P j).trans hd
    by_cases fn94 : ∃ i, i ≤ P.degreeOf j ∧ aeval y ((⇑(pderiv j))^[i] P) ≠ 0
    · refine Or.inr ⟨j, x3, h6, ?_⟩
      have h11 := Nat.find_spec fn94
      have x4 := fun i (hi : i < Nat.find fn94) => Nat.find_min fn94 hi
      have hpos : Nat.find fn94 ≠ 0 := by
        intro h0
        rw [h0] at h11
        exact h11.2 (by simpa using hy)
      have hi : Nat.find fn94 - 1 ≤ b := by omega
      have h14 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
      refine ⟨(⇑(pderiv j))^[Nat.find fn94 - 1] P, ⟨?_, ?_⟩, pderiv_pow_vars_subset j P _, ?_, ?_⟩
      · exact (pderiv_pow_totalDegree_le j P _).trans (hd.trans (by nlinarith))
      · calc sumMemSupportCoeffNatAbs ((⇑(pderiv j))^[Nat.find fn94 - 1] P)
            ≤ P.totalDegree ^ (Nat.find fn94 - 1) * sumMemSupportCoeffNatAbs P := sumMem_pderiv_pow_le j P _
          _ ≤ (X ^ b) ^ (Nat.find fn94 - 1) * X ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans h14) _) hl
          _ ≤ (X ^ b) ^ b * X ^ b :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (by omega) b) hi)
          _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
          _ ≤ X ^ ((b + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      · have h := x4 (Nat.find fn94 - 1) (by omega)
        push Not at h
        exact h (by omega)
      · rw [← Function.iterate_succ_apply' (⇑(pderiv j)), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
        exact h11.2
    · push Not at fn94
      obtain ⟨Q, x5, x6, h15, hQl, x7⟩ := ne_zero_and_vars j P hP y (fn94 _ le_rfl)
      have hc' : (Q.vars.filter (· ∉ Set.range t)).card ≤ n := by
        have hsub : Q.vars.filter (· ∉ Set.range t) ⊆
            (P.vars.filter (· ∉ Set.range t)).erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := x6 hi.1
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
            Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hi.2⟩⟩
        have h16 : j ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨x3, h6⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h16] at h
        omega
      have hQP : Q.vars ⊆ P.vars := fun i hi => Finset.mem_of_mem_erase (x6 hi)
      rcases ih Q hc' x5 (h15.trans hd)
          (hQl.trans hl) x7 with h | ⟨j', hj', h17, R, hR, h8, x2, hR1⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hQP hj', h17, R, hR, h8.trans hQP, x2, hR1⟩

theorem notMem_erase_update [Fintype ι] [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {y : ι → ℚ}
    (h : Not_memAevalEq T ρ y) {j : ι} (hj : j ∈ T) {R : MvPolynomial ι ℤ} (hR : R.vars ⊆ T)
    (h0 : aeval y R = 0)
    (h1 : aeval y (pderiv j R) ≠ 0) : Not_memAevalEq (T.erase j) (Function.update ρ j R) y := by
  have h9 : ∀ i ∉ T, i ≠ j := fun i hi hij => hi (hij ▸ hj)
  refine ⟨fun i hi => ?_, fun v fn94 ht => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using h0
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h10 => hi (Finset.mem_erase.2 ⟨hij, h10⟩)
  · have h11 : v j = 0 := by
      have hs := ht j (by simp)
      rw [Function.update_self, Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.1 hs).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [fn94 l (Finset.mem_erase.2 ⟨hlj, hl⟩), zero_mul]
        · rw [pderiv_eq_zero_of_notMem_vars fun hm => hl (hR hm), map_zero, mul_zero]
      · simp
    refine h.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · rw [hlj]
        exact h11
      · exact fn94 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    · have h' := ht i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne (h9 i hi)] at h'

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FintypeDecidableEqFinset

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V

theorem fintypeDecidable39 : FintypeDecidableEqFinset := by
  intro X b k ι _ _ T ρ y t H hX hE hH hHT hS hy
  rcases CountingFieldsBounds2.TowerConstants2.FintypeDecidableEqFinset.existsMv_comp_or_exists X b k hX y t _ H le_rfl hH hS.1 hS.2 hy with
    h | ⟨j, hj, h6, R, hR, h8, x2, hR1⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hHT hj, h6, R, hR,
      CountingFieldsBounds2.TowerConstants2.FintypeDecidableEqFinset.notMem_erase_update hE (hHT hj) (h8.trans hHT) x2 hR1⟩

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
