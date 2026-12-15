import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq2
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq4
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes6

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

def GlobalSystemFintypeDecidableEq2 : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ}
        (S : FinsetPrimesMem d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowDivLe S b J t → LogLeAnd n b C S.field105 J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.RangeStepFinite y →
        Pred52 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → field33 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.Pred6 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.mulAddMul4 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.oneNamespaceDefPred s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      Pred52 S (updateEqGt Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma pow_div_eq_pow {J : ℝ} (tendstoAtTop : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul tendstoAtTop]
  ring_nf

private lemma mul_add_mul_pow_mul_le_pow {k D c P L u : ℝ} (hu : 20 ≤ u) (h6 : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (h8 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma add_pow_mul_le_pow {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma mul_div_add_mul_add_one_mul {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma mul_mul_pow {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (isHomogeneousSubOne2 : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have h6 : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ h6]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq isHomogeneousSubOne2]
  linarith

theorem globalSystem42 : GlobalSystemFintypeDecidableEq2 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs x2
  obtain ⟨h6, h8⟩ := hk
  have h9 : (0 : ℝ) ≤ J := by linarith [hB.le12]
  have h10 : (20 : ℝ) ≤ t := by linarith [hB.leAndMul.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h11 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg h9 _
  have h14 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := pow_div_eq_pow h9 j
  have h15 : J = u ^ 20 := by rw [← h14]; norm_num
  have h16 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← h15]; exact hB.powMulAddLe
  have h17 : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h16
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ h11 (by linarith [hB.le16])
      _ ≤ (u ^ 2) ^ 10 := h16
      _ = u ^ 20 := by ring
  have h18 (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ h11 hj).trans htu
  have h19 : (20 : ℝ) ≤ u := by linarith [h18 1 le_add_self, pow_one t]
  have tendstoAtTop : u ≤ J := by rw [h15]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := h8.trans (h18 9 (by norm_num))
  have h20 : (H : ℝ) ≤ u := hH.trans (h18 10 (by norm_num))
  have h22 : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ h11 (by omega)
    _ ≤ u ^ 2 := h17
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← h14]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ x2
  have h24 : F.mulAddMul4 S ≤ u ^ 30 := by
    refine mul_add_mul_pow_mul_le_pow h19 (by positivity) hku ?_ (hN.field105.trans (h18 2 (by norm_num)))
      (by positivity) h22 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← h14]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ h24, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [h15]; ring]
    exact (globalSystem94 F S s hy hs).2.2.2.trans (add_pow_mul_le_pow h19 h24 (by positivity) h22 hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← h14]; norm_num]
    exact_mod_cast h22
  have h25 : u ^ 200 ≤ S.field75 :=
      by rw [show u ^ 200 = J ^ 10 by rw [h15]; ring]; exact hN.field75
  have h26 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.field75 ∧ 2 * H < S.field75 := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.field75 by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.field75 by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h15, inv_pow, ← pow_mul]
  refine globalSystem27 S _ _ _ _ _ _ _ _ _
    (globalSystem90 F S s a e p m _ hn hαγ hL hy hR hI h6 hp hs hT).1 ?_ le_rfl ?_
  ·
    refine mul_mul_pow (Nat.one_le_cast.mpr h6) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.field22 k _ (hku.trans tendstoAtTop) (by positivity)
        (ha.trans ((h18 3 (by norm_num)).trans tendstoAtTop))).2
      have x3 := (finImp5 n S.κ _ _ S.zeroLe5 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.powDivLeAnd
      have h27 : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg h27 (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [h15]; ring]
    linarith [mul_div_add_mul_add_one_mul h19 hku (by positivity) h22 h24 hη]

end ExplicitBounds2.NSFactPrimeAnd
