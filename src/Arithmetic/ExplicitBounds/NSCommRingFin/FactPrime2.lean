import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime

section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet

private theorem wdeg_one_imp_single {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : VarT dep) (e : ℕ) :
    wdeg p (1 : ι → ℝ) (Finsupp.single w e) = e * varWt p w := by
  simp [wdeg, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem monomial_single_add_one {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : VarT dep) (e : ℕ) (a : Mon dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem pow_mul_option_eq (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (fn94 : v ∈ wtLEEqGt p K n x (c * (p / p ^ n))) (a : Mon fun _ : Option η => n)
    (N : ℕ) (hN : wdeg p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ wtLEEqGt p K n x (c * N * (p / p ^ n) + wdeg p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := pow_mem_wtLE_mul fn94 N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [wdeg] using h
  | single_add w e a _ he ih =>
    rw [monomial_single_add_one]
    rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_one_imp_single] at hN ⊢
    have ha : 0 ≤ wdeg p 1 a := zero_le36 (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have h6 : varWt (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [varWt]
      rw [h6] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine monotone_wtLE p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have h6 : varWt (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          varWt (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := zero_lt_varWt (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := pow_mem_wtLE_mul (one_coeff_one_mem K x (⟨(l, j), hj⟩ : VarT fun _ : η => n)) e
      rw [mul_left_comm]
      convert mul_mem_wtLE_add hx (ih N (by nlinarith)) using 2
      · rw [h6]
        ring
      · rfl

variable (p K n) in
theorem option_eq_gt_elim_teichmuller_monomial_one (x : η → WittVector p S) (u : S) (a : Mon fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : Mon fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        wdeg p 1 a = m * ((p : ℝ) / p ^ n) + wdeg p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [wdeg]⟩
  | single_add w e a _ he ih =>
    rw [monomial_single_add_one, wdeg_add_eq_wdeg_add_wdeg, wdeg_one_imp_single]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have h6 : varWt (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [varWt]
          rw [h6, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : VarT fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (monomial_single_add_one x w e b).symm
      · rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_one_imp_single, hd]
        have h6 : varWt p w = varWt (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [h6]
        ring

theorem factPrime36 : FactPrimeField11 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu fn94 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have h8 : v ∈ wtLEEqGt p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using fn94 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h9 : wdeg p 1 a ≤ k := mem_wtLE_dep_iff.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (monotone_wtLE p K n x ?_ (pow_mul_option_eq x hvu h8 a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end ExplicitBounds2.NSCommRingFin
