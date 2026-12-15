import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime
import Arithmetic.ExplicitBounds.NSAevalMem.AevalMem

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] (x : η → WittVector p S)

private theorem aeval_esymm_fin_mem {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ wtLEEqGt p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with x2 | x2
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (hcard ▸ x2)]
    simp
  have h6 : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
    rw [hs, Multiset.map_map]; rfl
  have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
  rw [h6, hcard, Nat.sub_sub_self x2] at hc
  obtain ⟨l, hl⟩ := he (N - b) (by omega)
  have h8 : s.esymm b = (((-1) ^ b : ℤ) : S) * (x l).coeff 0 := by
    rw [← hl, hc, ← mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
      Even.neg_one_pow ⟨b, rfl⟩, one_mul]
  rw [h8]
  exact mul_mem_wtLE _ (by simpa [varWt] using one_coeff_one_mem K x ⟨(l, 0), hn⟩)

private theorem sum_pow_mem_wtLE {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ wtLEEqGt p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  suffices key : MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      wtLEEqGt p K n x (a * ((p : ℝ) / p ^ n)) by
    simpa [MvPolynomial.psum] using key
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [MvPolynomial.psum] using mul_mem_wtLE (N : ℤ) (one_mem_wtLE_zero p K n x)
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
  · have h := mul_mem_wtLE ((-1) ^ (a + 1) * a) (aeval_esymm_fin_mem (K := K) x e hn he ha)
    push_cast at h
    refine monotone_wtLE p K n x ?_ h
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · obtain ⟨hc1, x2⟩ := Finset.mem_filter.1 hc
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
    have h6 : 0 < c.1 ∧ c.1 < a := by simpa using x2
    have h := mul_mem_wtLE ((-1) ^ c.1)
      (mul_mem_wtLE_add (aeval_esymm_fin_mem (K := K) x e hn he h6.1) (ih c.2 (by omega)))
    push_cast at h
    rw [← mul_assoc] at h
    refine monotone_wtLE p K n x ?_ h
    have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]

variable (K n) in
private def spanAbsExistsMemWtLE {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ wtLEEqGt p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

private theorem monotone_spanAbs {N : ℕ} (e : Fin N → S) : Monotone (spanAbsExistsMemWtLE K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, monotone_wtLE p K n x (by linarith) hs, rfl⟩

private theorem one_fin_imp_mem {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ spanAbsExistsMemWtLE K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using one_mem_wtLE_zero p K n x, by funext i; simp⟩

private theorem mul_mem_spanAbs_add {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ spanAbsExistsMemWtLE K n x e a) (hg : g ∈ spanAbsExistsMemWtLE K n x e b) :
    f * g ∈ spanAbsExistsMemWtLE K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [spanAbsExistsMemWtLE, spanAbsExistsMemWtLE, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, monotone_wtLE p K n x (le_of_eq ?_)
    (mul_mem_wtLE_add hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

private theorem sum_mem_wtLE {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ spanAbsExistsMemWtLE K n x e γ) : ∑ i, f i ∈ wtLEEqGt p K n x γ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, s, hs, rfl⟩ := hf
    have h := mul_mem_wtLE_add (sum_pow_mem_wtLE x e hn he a) hs
    rw [add_sub_cancel, Finset.sum_mul] at h
    exact h
  | zero => simp
  | add f g _ _ hf hg => simpa [Finset.sum_add_distrib] using add_mem hf hg
  | smul c f _ hf => simpa [Finset.smul_sum] using Submodule.smul_mem _ c hf

end Roots

theorem sum_mem_wtLE2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n N : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) {k : ℝ}
    (hn : 0 < n) (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {y : Fin N → S}
    (hy : y ∈ wtLEEqGt p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k) :
    ∑ i, y i ∈ wtLEEqGt p K n x k := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_mem_wtLE x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine NSAevalMem.aeval_mem2 (spanAbsExistsMemWtLE K n x e) (monotone_spanAbs x e)
    (one_fin_imp_mem x e) (fun _ _ _ _ => mul_mem_spanAbs_add x e)
    (fun v => (1 : Option η → ℝ) v.1.1 * varWt p v) _ ?_ Q k fun m hm => mem_wtLE_dep_iff.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, monotone_wtLE p K n x (le_of_eq (by simp [varWt]))
        (one_mem_wtLE_zero p K n x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [varWt] using one_coeff_one_mem K x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end ExplicitBounds2.NSCommRingFin
