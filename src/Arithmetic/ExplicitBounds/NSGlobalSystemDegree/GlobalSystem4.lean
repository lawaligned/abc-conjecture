import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SumMemSumMemMulLogLeSumSub
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.RelInclOfZeroOne

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone

private theorem sum_mem_relIncl_mul_factorization_zero_one {A : GlobalSystem} (d : DegreeFn A) {k : ℕ} (E : Data2FinImpMatrixFin A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.Pred49 (0, 1))
    (hs' : E.Pred49 ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, NSMemAnd.relInclOfWindow ℓ ((G : ℝ) * u.factorization ℓ) ((E.eq20 (0, 1)).step a)
      ((E.eq20 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ NSAuxTruncLe.sumMemRangeMulEqAdd E ℓ := by
  set f : ℤ → ℝ := fun a => NSMemAnd.relInclOfWindow ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.eq20 (0, 1)).step a) ((E.eq20 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : ProjLine.IntegralIn (E.eq20 (0, 1)) E.eq_add := by
    have h := E.toData2.integralIn13 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.eq502 h₀] at h
  have hI₁ : ProjLine.IntegralIn (E.eq20 ((s : ℚ), 1)) E.eq_add := by
    have h := E.toData2.integralIn13 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.eq502 hs'] at h
  have h6 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.eq_add)).image fun j : ℕ => (E.eq_add : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.eq_add : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.eq_add : ℝ) := by exact_mod_cast h
      have e₀ : (E.eq20 (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.eq20 (0, 1)).anti hc)
      have e₁ : (E.eq20 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.eq20 ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, NSMemAnd.relInclOfWindow, e₀,         e₁, Closed2.window]
      rw [(A.pl ℓ).T.rel2 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.eq_add : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.eq_add - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.eq_add : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.eq20 (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.eq20 (0, 1)).anti hc)
      simp only [hf, NSMemAnd.relInclOfWindow, e₀, GlobalSystem.inclOf_bot_eq_bot]
      rw [(A.pl ℓ).T.rel2 bot_le, ENNReal.toReal_zero]
  have h8 : ∀ j ∈ Finset.range (2 * E.eq_add),
      f ((E.eq_add : ℤ) - j) ≤ A.relInclOfMapCastMatInclOf ℓ (NSAuxTruncLe.ev 0 (j + 1)) (E.fn138 (j + 1)) := by
    intro j _
    have h := rel_inclOf_zero_one E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, NSMemAnd.relInclOfWindow, GlobalSystem.relIncl_eq_relIncl_toReal]
    push_cast
    exact ENNReal.toReal_mono
      (GlobalSystem.relIncl_ne ℓ (d.summable _ _ (GlobalSystem.struct40 E.toData2 E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.eq_add), f ((E.eq_add : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ NSAuxTruncLe.sumMemRangeMulEqAdd E ℓ := Finset.sum_le_sum h8

theorem globalSystem48 : GlobalSystemDegreeFnDataFin := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => NSFinsetPrimesImp.fn209 A u G ((E.eq20 (0, 1)).step a)
    ((E.eq20 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ sumSubZero d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ NSAbsFinEq.ImpImp5.fn191 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            NSMemAnd.relInclOfWindow ℓ ((G : ℝ) * u.factorization ℓ) ((E.eq20 (0, 1)).step a)
              ((E.eq20 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, NSFinsetPrimesImp.fn209, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ NSAbsFinEq.ImpImp5.fn191 u, NSAuxTruncLe.sumMemRangeMulEqAdd E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (sum_mem_relIncl_mul_factorization_zero_one d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ sumSubZero d E := sum_mem_sumMem_mul_log_le_sumSub d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => sumSubZero d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end ExplicitBounds2.NSGlobalSystemDegree
