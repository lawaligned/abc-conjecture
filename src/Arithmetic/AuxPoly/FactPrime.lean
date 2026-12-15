import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.SpanAbsLeSpanAbs

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

private theorem card_varT_eq (r n : ℕ) : Fintype.card (VarT (constDep r n)) = r * n := by
  let e : VarT (constDep r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weight_varT_constDep_add_one_eq_gt (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : Mon (constDep r (m + 1))) :
    (weight (fun v : VarT (constDep r (m + 1)) => p ^ v.1.2) a : ℝ) = wdeg p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, varWt, Pi.one_apply, one_mul, constDep]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem factPrime50 : FactPrimeImpFactPrimeImpField := by
  intro x2 x3 low p _ K _ _ _ r m N Q γ hN hp hQ hγ x4
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h6 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold auxDegree
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h8 : Q ∈ wtLE p _ K 1 (N : ℕ) := mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hγ a ha).le.trans x4
  obtain ⟨ρ, R, hρ, x5, hRs, x6, x7⟩ :=
    x2 p K r m Q N 1 (N + 1) hQ h8 Nat.one_pos hN (by rw [mul_one]) h6
  set w : VarT (constDep r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have m2 : MemSupportWeight w R (c * ρ) := by
    intro a ha
    have h1 := mem_wtLE_dep_iff.1 x7 a ha
    have h2 := weight_varT_constDep_add_one_eq_gt p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, x8, h9, x9, x10⟩ := x3 p (VarT (constDep r (m + 1))) K w _ _ R ρ c hρ x5 hRs x6 m2
  have h10 : ∀ a ∈ G.support, wdeg p 1 a ≤ auxDegree r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (VarT (constDep r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (x10 a ha)
    rw [weight_varT_constDep_add_one_eq_gt p a, card_varT_eq, hc] at h1
    unfold auxDegree
    push_cast at h1 ⊢
    have h2 : wdeg p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 x8
  set G' := AuxPoly.comp p _ K (wdeg p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if wdeg p 1 a = wdeg p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', AuxPoly.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h11 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h14 : G' ∈ wtEq p _ K 1 (wdeg p 1 a₀) := by
    refine mem_wtEq_dep_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h15 : G' ∈ supported K {v : VarT (constDep r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h9 ⊢
    intro v fn94
    obtain ⟨d, hd, x11⟩ := (mem_vars_iff_mem_support v).1 fn94
    exact h9 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, x11⟩)
  have h16 : G' ∈ spanAbsExistsMonDep p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := AuxPoly.comp_dep_mul_mem (δ := wdeg p 1 a₀) hγ x9 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (spanAbsExistsMonDep p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (AuxPoly.mem34 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h17⟩ := low p K r m G' (wdeg p 1 a₀) h11 h15 h14
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h10 a₀ ha₀)
  · rw [h17]
    refine AuxPoly.spanAbs_le_spanAbs3 ?_ Q (AuxPoly.mem_spanAbs_add_wdeg h16 I)
    push_cast
    linarith

end Arithmetic2.AuxPoly
