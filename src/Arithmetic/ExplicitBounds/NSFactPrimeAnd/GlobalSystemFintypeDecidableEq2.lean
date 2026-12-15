import Arithmetic.ExplicitBounds.NSFactPrimeAnd.FactPrimeNeZeroModPSystemStruct
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq3
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem3
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes2
import Arithmetic.CoreLib.ModP.PushforwardEqAverageEqPushforwardEq
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

def GlobalSystemFintypeDecidableEq6 : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ}
        (S : FinsetPrimesMem d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.RangeStepFinite y → Pred52 S Z a y e p m →
    field33 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.field75 ∧
        2 * H < S.field75 → F.Pred6 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := totalOf n S.κ (fun j => a (α, j)) - totalOf n S.κ (fun j => a (γ, j)) + S.field22 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.mulAddMul4 S / S.η + 2 * (k + 1) * T
    Pred52 S (updateEqGt Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', EqGtExists S Z (p - π') m'' → m' + m'' < S.fn268.card →
        k * sqrtEqGt S a 0 ^ 2 - μ - δ * sqrtEqGt S a 0 ≤ nrm (F.oneNamespaceDefPred s).average2 * sqrtEqGt S a 0 ∧
            nrm (F.oneNamespaceDefPred s).average2 ≤ k * sqrtEqGt S a 0 + δ

private theorem isUnit3 (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem aux173 {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.fn268) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (h6 : 2 * k + 8 ≤ S.field75)
    (hint : field33 (fun j => a (α, j)) (fun j => a (γ, j)))
    (h8 : ∀ (g : RenamingGroup) E, IsUniformEqGt ((P : ℕ) ^ n) (permuteDefUpdateEq g Z) E p →
      dist (A.pushforwardEqRes P (g • y)) (S.eq32 P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (h9 : dist (A.pushforwardEqRes P (F.oneNamespaceDefPred s)) (frobLimitImageExtend (K := AlgebraicClosure (ZMod P)) P
      (fun v => algebraMapZModAlgebraicClosure (N v : ZMod P)) (fun v => A.pushforwardEqRes P (F.fn159.z v))
        (algebraMapZModAlgebraicClosure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → Omega → ZMod ((P : ℕ) ^ n)) (hE : IsUniformEqGt ((P : ℕ) ^ n) Z E (p - π')) :
    let h10 := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := nrm (S.eq32 P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := totalOf n S.κ (fun j => a (α, j)) - totalOf n S.κ (fun j => a (γ, j)) +
      S.field22 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ inner_ (A.pushforwardEqRes P (F.oneNamespaceDefPred s)) (S.eq32 P h10 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.pushforwardEqRes P (F.oneNamespaceDefPred s)) (S.eq32 P h10 a) ≤ δ / k + √(2 * μ / k) ∧
      nrm (A.pushforwardEqRes P (F.oneNamespaceDefPred s)) ≤ k * r + δ := by
  refine factPrime29 (P : ℕ) (A.res P) n (S.eq32 P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.memAddFintypeLam P hP) (S.field123 P hP α γ a k hαγ hint h6) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) h9
  have x2 := fintypeDecidable30 _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have h11 := fintypeDecidable31 _ _ _ _ _ π' x2 (fintypeImp15 _ _ _ (F.predPermuteDefTranslation v))
  rw [sub_add_cancel] at h11
  simpa only [Int.cast_one, one_mul, F.eqTranslationSmul] using h8 (F.translation v) _ h11

theorem globalSystem90 : GlobalSystemFintypeDecidableEq6 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ x2 _ hrep hint hk x3 hadm hT
    δ μ m'
  obtain ⟨h6, x4⟩ := x3
  obtain ⟨B, hB, x5⟩ := globalSystem9 S _ _ _ _
    (globalSystem62 S Z _ y e p m hrep (globalSystem53 S a).1 x2)
    (globalSystem96 F S s T hadm x4 hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP x6 E' x7 => ?_⟩, fun m'' x8 hcard => ?_⟩
  · obtain ⟨h8, hnd, hinj, -, h9⟩ := x5 P hP x6
    obtain ⟨E, hE, rfl⟩ :=
      fintypeDecidable32 _ Z E' (p - π') α γ s.2 s.1 hαγ (isUnit3 P n
          hnd) x7
    rw [GlobalSystem.pushforwardEq_smul_eq_smul]
    exact (aux173 F S s a e p hP hn hαγ hk h6 hint h8 hnd hinj h9 E hE).2.1
  · obtain ⟨P, hP, ⟨h8, hnd, hinj, -, h9⟩, E, hE⟩ :=
      globalSystem19 S _ _ (globalSystem9 S _ _ _ _ ⟨B, hB', x5⟩ x8) hcard
    obtain ⟨h11, -, h14⟩ :=
      aux173 F S s a e p hP hn hαγ hk h6 hint h8 hnd hinj h9 E hE
    have h15 := (fintypeDecidable30 _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (isUnit3 P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = h10 at h11 h15
    rw [(globalSystem63 S P E a a hP hE.1).2.1] at h11 h14
    refine ⟨h11.trans ?_, (RFiltration.nrm_average_le (L := A.M.Sub Unit) A.mass _).trans
      ((GlobalSystem.nrm_pushforwardEq_eq_nrm P _).symm.trans_le h14)⟩
    rw [← (globalSystem63 S P h10 a a hP h15).2.1, ← GlobalSystem.nrm_pushforwardEq_eq_nrm P, ModP.Lift.pushforwardEq_average_eq_pushforwardEq]
    have hip := RFiltration.inner__average_eq_inner_ (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.pushforwardEqRes P (F.oneNamespaceDefPred s)) (S.eq32 P h10 a)
    rw [(S.memAddFintypeLam P hP).mean _ a h15, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((abs_inner__abs_le_nrm_mul_nrm _ _).trans
      (mul_le_mul_of_nonneg_left
        (RFiltration.nrm_average_le (L := (A.res P).M.Sub Unit) (A.res P).mass _) (zero_le_nrm _)))

end ExplicitBounds2.NSFactPrimeAnd
