import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.SpanAbsLeSpanAbs

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

private theorem mem_supported3 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem mul_varWt_le_varWt {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : VarT (constDep r n)} (fn94 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * varWt p v ≤ varWt p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [varWt, constDep, fn94, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem varWt_le_wdeg_one {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : VarT (constDep r n)} {a : Mon (constDep r n)}
    (ha : a y ≠ 0) : varWt p y ≤ wdeg p 1 a := by
  have h := wdeg_add_eq_wdeg_add_wdeg (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, AuxPoly.wdeg_single_eq_mul_one_mul_varWt] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := AuxPoly.zero_le_wdeg_one2 (p := p) (a.erase y)
  have h3 := zero_lt_varWt (p := p) y
  nlinarith

theorem factPrime128 : FactPrimeImpFieldSet := by
  intro field2 dvd two ext pow x2 x3 x4 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ x5 he hp x6
  classical
  by_contra hnot
  let M : Submonoid (Alg K (constDep r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (spanAbsExistsMonDep p (c + 2 * δ) Q : Set (Alg K (constDep r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h6 => hnot ⟨x, hx, h6.2, h6.1⟩
  obtain ⟨q, hq, h8, h9⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h9 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, x7, hRS, x8, x9⟩ := pow p K r m S Q c γ δ e hS hQ hδ x5 he x6
  have w1 : WdegOneLe p q (ρ * δ) R := by
    refine x2 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ x8
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h8
  have h10 : R ∈ wtLE p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have h11 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h14 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast h11
    exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 x9 a ha).trans h14
  obtain ⟨F, x10, x11, x12⟩ := x3 p K r (m + 1) q R (ρ * δ) hq x7 h10 w1
  have hF0 : F ≠ 0 := x10.ne_zero
  have h15 : F ∈ supported K S := dvd _ K S F R x7 hRS x11
  have h16 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h17 : F ∈ q := by
    obtain ⟨a, ha⟩ := h16
    have h := x12 a ha 0 (by
      rw [AuxPoly.wdeg_zero_mon_dep_eq_zero]
      exact div_nonneg (AuxPoly.zero_le_wdeg_one2 a) hp0.le)
    rwa [zero_eq8, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h17 (mem_supported3 h15 h))
  obtain ⟨v, h18, h19⟩ := x4 p K r (m + 1) F x10
  set G := D p K (Finsupp.single v 1) F with hG
  have h20 : wdeg p 1 (Finsupp.single v 1) = varWt p v := by
    rw [AuxPoly.wdeg_single_eq_mul_one_mul_varWt, Nat.cast_one, one_mul]
  have h22 : G ∈ q := by
    refine x12 a ha _ ?_
    rw [h20, le_div_iff₀ hp0, mul_comm]
    exact (mul_varWt_le_varWt h18 hy).trans (varWt_le_wdeg_one hay)
  have h24 : G ∈ supported K S := field2 p K r (m + 1) S hS _ F h15
  have h25 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' h16 (wdeg p 1)
    have h26 : F ∈ wtLE p _ K 1 (F.support.sup' h16 (wdeg p 1)) :=
      mem_wtLE_dep_iff.2 fun b hb => Finset.le_sup' (wdeg p 1) hb
    have x13 := mem_wtLE_dep_sub (Finsupp.single v 1) h26
    have h27 : H ≠ 0 := by
      rintro rfl
      exact h19 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h27)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * varWt p u) F H a₁ ha₁ b hb).2
    change wdeg p 1 a₁ + wdeg p 1 b ≤ wdeg p 1 d at hle
    rw [← hH] at hd
    have h28 := mem_wtLE_dep_iff.1 x13 d hd
    rw [h20, ht] at h28
    have := AuxPoly.zero_le_wdeg_one2 (p := p) b
    have := zero_lt_varWt (p := p) v
    linarith
  obtain ⟨H, h29, h27, h30⟩ := two _ K S y F G x10 h15 h24 h25
  have h33 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h17, h22⟩)) h29
  exact h27 (hout H h33 h30)

end Arithmetic2.AuxPoly
