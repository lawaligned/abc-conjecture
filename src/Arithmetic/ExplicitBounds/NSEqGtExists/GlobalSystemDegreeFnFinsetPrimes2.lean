import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem3
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

section Sec137

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {S : FinsetPrimesMem d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem abs_average_abs_le2 {P : Nat.Primes} (hP : P ∈ S.fn268)
    {E : σ → Omega → ZMod ((P : ℕ) ^ n)} (hU : IsUniform fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.pushforwardEqRes P y) (S.eq32 P E a) ≤ e) : |y.average| ≤ e := by
  have h := RFiltration.abs_average_sub_average (L := (A.res P).M.Sub Unit) (A.res P).mass (A.pushforwardEqRes P y)
    (S.eq32 P E a)
  rw [GlobalSystem.pushforwardEq_average_eq_average, (S.memAddFintypeLam P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem zMod_pow_isUniform_eq_of_exists_mem {Z : σ → omegaImpVariable} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : Pred52 S Z a y e p m)
    (h' : Pred52 S Z b y' e' p m') (hy : S.Pred65 y) (hy' : S.Pred65 y')
    (hF : EqGtExists S Z p m'') (hlt : m + m' + m'' + S.mulThresholdAdd < S.fn268.card) :
    ∃ P ∈ S.fn268, ∃ E : σ → Omega → ZMod ((P : ℕ) ^ n), (IsUniform fun ω α => E α ω) ∧
      dist (A.pushforwardEqRes P y) (S.eq32 P E a) ≤ e ∧ dist (A.pushforwardEqRes P y') (S.eq32 P E b) ≤ e' ∧
      dist y y' ≤ dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') + S.sqrtMulField ∧
      inner_ (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') ≤ inner_ y y' + S.sqrtMulField ^ 2 / 2 := by
  have hM := globalSystem9 S _ _ _ _ (globalSystem9 S _ _ _ _ (globalSystem9 S _ _ _ _ h h') hF)
    (globalSystem89 S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := globalSystem19 S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end Sec137

def GlobalSystemDegreeFnFinsetPrimes21 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    Pred52 S Z a y e p m → Pred52 S Z b y' e' p m' → S.Pred65 y → S.Pred65 y' →
    Pred52 S Z (a + b) (y ⊞₂ y') (e + e' + S.sqrtMulField) p (m + m' + S.mulThresholdAdd)

theorem globalSystem32 : GlobalSystemDegreeFnFinsetPrimes21 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := globalSystem44 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  change dist (A.pushforwardEqRes P (y ⊞₂ y')) (S.eq32 P E (a + b)) ≤ _
  rw [(S.memAddFintypeLam P hP).add E a b hE.1]
  exact hT P hP h6 E hE

def GlobalSystemDegreeFnFinsetPrimes8 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    Pred52 S Z a y e p m → Pred52 S Z b y' e' p m' → S.Pred65 y → S.Pred65 y' →
        EqGtExists S Z p m'' →
    m + m' + m'' + S.mulThresholdAdd < S.fn268.card →
    |dist y y' - sqrtEqGt S a b| ≤ e + e' + S.sqrtMulField ∧
      |inner_ y y' - sumMulEqMin S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * sqrtEqGt S b 0 + e' * nrm y + S.sqrtMulField ^ 2 / 2

theorem globalSystem26 : GlobalSystemDegreeFnFinsetPrimes8 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := zMod_pow_isUniform_eq_of_exists_mem h h' hy hy' hF hlt
  obtain ⟨hdist, -, h6⟩ := globalSystem63 S P E a b hP hU
  have hnb := (globalSystem63 S P E b a hP hU).2.1
  have hlip : dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') ≤ dist y y' := by
    simpa using (GlobalSystem.pushforwardEq P).dist_le_mul y y'
  have x2 := GlobalSystem.inner__le_inner__pushforwardEq P y y'
  constructor
  · have q := dist_dist_dist_le (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') (S.eq32 P E a) (S.eq32 P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (abs_inner__sub_inner_ (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') (S.eq32 P E b))
    have i₂ := abs_le.1 (abs_inner__sub_inner_ (S.eq32 P E b) (A.pushforwardEqRes P y) (S.eq32 P E a))
    rw [inner__eq_inner_ (S.eq32 P E b), inner__eq_inner_ (S.eq32 P E b), hnb] at i₂
    rw [GlobalSystem.nrm_pushforwardEq_eq_nrm] at i₁
    have m₁ : nrm y * dist (A.pushforwardEqRes P y') (S.eq32 P E b) ≤ e' * nrm y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (zero_le_nrm _)
    have m₂ : sqrtEqGt S b 0 * dist (A.pushforwardEqRes P y) (S.eq32 P E a) ≤ e * sqrtEqGt S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← h6, abs_le]
    generalize S.sqrtMulField ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def GlobalSystemDegreeFnFinsetPrimes16 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    Pred52 S Z a y e p m → EqGtExists S Z p m'' → m + m'' < S.fn268.card →
    |nrm y - sqrtEqGt S a 0| ≤ e ∧ |nrm y.average2 - sqrtEqGt S a 0| ≤ e ∧ |y.average| ≤ e

theorem globalSystem52 : GlobalSystemDegreeFnFinsetPrimes16 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := globalSystem19 S _ _ (globalSystem9 S _ _ _ _ h hF) hlt
  have hd : dist (A.pushforwardEqRes P y) (S.eq32 P E a) ≤ e := hT E hE
  have hn := (globalSystem63 S P E a a hP hE.1).2.1
  have hm : (S.eq32 P E a).average = 0 := (S.memAddFintypeLam P hP).mean E a hE.1
  have hyc : A.pushforwardEqRes P y.average2 = (A.pushforwardEqRes P y).average2 := by
    rw [show y.average2 = y.aux30 (-y.average) from rfl, GlobalSystem.pushforwardEq_aux_eq_pushforwardEq, ← GlobalSystem.pushforwardEq_average_eq_average P y]
    rfl
  have h6 : (S.eq32 P E a).average2 = S.eq32 P E a := by
    rw [show (S.eq32 P E a).average2 = (S.eq32 P E a).aux30 (-(S.eq32 P E a).average) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, abs_average_abs_le2 hP hE.1 hd⟩
  · rw [← GlobalSystem.nrm_pushforwardEq_eq_nrm P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← GlobalSystem.nrm_pushforwardEq_eq_nrm P y.average2, hyc, ← hn, ← h6]
    exact (abs_dist_sub_le _ _ 0).trans
      ((RFiltration.dist_average_le_dist_average (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def GlobalSystemDegreeFnFinsetPrimes22 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    Pred52 S Z a y e p m → Pred52 S Z b y' e' p m' → S.Pred65 y → S.Pred65 y' →
        EqGtExists S Z p m'' →
    m + m' + m'' + S.mulThresholdAdd < S.fn268.card →
    |inner_ y.average2 y'.average2 - sumMulEqMin S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * sqrtEqGt S b 0 + e' * nrm y + S.sqrtMulField ^ 2 / 2 + e * e'

theorem globalSystem16 : GlobalSystemDegreeFnFinsetPrimes22 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (globalSystem26 S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := zMod_pow_isUniform_eq_of_exists_mem h h' hy hy' hF hlt
  have x2 := abs_average_abs_le2 hP hU d₁
  have h6 := abs_le.1 <| (abs_mul y.average y'.average).trans_le <|
    mul_le_mul x2 (abs_average_abs_le2 hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans x2)
  rw [RFiltration.inner__average_eq_inner_ (show CoreLib.totalOf (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.sqrtMulField ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, h6.1, h6.2]

end ExplicitBounds2.NSEqGtExists
