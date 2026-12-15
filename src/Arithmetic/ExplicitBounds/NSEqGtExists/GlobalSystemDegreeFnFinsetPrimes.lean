import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem
import Arithmetic.CoreLib.ModP.PushforwardEqAverageEqPushforwardEq
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist
import Arithmetic.CoreLib.ModP.PermutePairedEqPaired
import Arithmetic.ExplicitBounds.GlobalSystem
import Arithmetic.ExplicitBounds.FintypeImp2
import Arithmetic.ExplicitBounds.FintypeDecidable

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

def GlobalSystemDegreeFnFinsetPrimes35 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      Pred46 S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → Pred46 S Z w y e' p' m'

theorem globalSystem27 : GlobalSystemDegreeFnFinsetPrimes35 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h6 E hE => (h P hP h6 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def GlobalSystemDegreeFnFinsetPrimes25 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ), Pred46 S Z w y e p m →
      Pred46 S Z (fun P E => (w P E).average2) y.average2 e p m

theorem globalSystem93 : GlobalSystemDegreeFnFinsetPrimes25 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  rw [ModP.Lift.pushforwardEq_average_eq_pushforwardEq]
  exact (RFiltration.dist_average_le_dist_average (show CoreLib.totalOf ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP h6 E hE)

def GlobalSystemDegreeFnFinsetPrimes26 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → omegaImpVariable) (π :
          ℝ),
      Pred46 S Z w y e p m → Pred48 Z Z' π → Pred46 S Z' w y e (p - π) m

theorem globalSystem43 : GlobalSystemDegreeFnFinsetPrimes26 := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h6 E hE => h P hP h6 E ?_⟩
  simpa using fintypeDecidable31 _ Z' Z E (p - π) π hE (fintypeImp15 Z Z' π hoff)

def GlobalSystemDegreeFnFinsetPrimes13 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      Pred46 S Z w y e p m → dist y' y ≤ e' → Pred46 S Z w y' (e + e') p m

theorem globalSystem37 : GlobalSystemDegreeFnFinsetPrimes13 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  have h8 : dist (A.pushforwardEqRes P y') (A.pushforwardEqRes P y) ≤ dist y' y := by
    simpa using (GlobalSystem.pushforwardEq P).dist_le_mul y' y
  linarith [dist_triangle (A.pushforwardEqRes P y') (A.pushforwardEqRes P y) (w P E), h P hP h6 E hE]

def GlobalSystemDegreeFnFinsetPrimes34 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (w' : primesImpOmegaImpZMod A n σ) (e' :
          ℝ),
      Pred46 S Z w y e p m →
    (∀ P ∈ S.fn268, ∀ E, IsUniform (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        Pred46 S Z w' y (e + e') p m

theorem globalSystem33 : GlobalSystemDegreeFnFinsetPrimes34 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  linarith [dist_triangle (A.pushforwardEqRes P y) (w P E) (w' P E), h P hP h6 E hE, hw P hP E hE.1]

def GlobalSystemDegreeFnFinsetPrimes24 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ), Pred46 S Z w y e p m →
      MemRenamingGroupIsUniform S w → (∀ α, Loc (Z α)) →
    S.ExistsFinsetPrimesCardLe m fun P => ∀ (g : RenamingGroup) E, IsUniformEqGt ((P : ℕ) ^ n) (permuteDefUpdateEq g Z) E p →
        dist (A.pushforwardEqRes P (g • y)) (w P E) ≤ e

theorem globalSystem62 : GlobalSystemDegreeFnFinsetPrimes24 := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h6 g E hE => ?_⟩
  have eqGt5 : permuteDefUpdateEq g⁻¹ (permuteDefUpdateEq g Z) = Z := funext
      fun α => ModP.NSOneAndImp.permute_inv_permute_eq g (Z α)
  have h10 : IsUniformEqGt ((P : ℕ) ^ n) Z (fun α => permute g⁻¹ (E α)) p := by
    simpa [eqGt5] using fintypeDecidable18 _ (permuteDefUpdateEq g Z) E p hE (fun α => (hL α).permute g) g⁻¹
  have h11 : (fun α => permute g (permute g⁻¹ (E α))) = E := funext fun α => by
    simpa using ModP.NSOneAndImp.permute_inv_permute_eq g⁻¹ (E α)
  have key := hw P hP (fun α => permute g⁻¹ (E α)) g h10.1
  rw [h11] at key
  have h8 : A.pushforwardEqRes P (g • y) = g • A.pushforwardEqRes P y := GlobalSystem.pushforwardEq_eqEq_eq_res P g y
  rw [← key, h8, _root_.dist_smul]
  exact h P hP h6 _ h10

def GlobalSystemDegreeFnFinsetPrimes39 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (g : RenamingGroup), Pred46 S Z w y e
          p m →
      MemRenamingGroupIsUniform S w → (∀ α, Loc (Z α)) → Pred46 S (permuteDefUpdateEq g Z) w (g • y) e p m

theorem globalSystem36 : GlobalSystemDegreeFnFinsetPrimes39 := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := globalSystem62 S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h6 E hE => h P hP h6 g E hE⟩

def GlobalSystemDegreeFnFinsetPrimes18 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → omegaImpVariable) (Y : τ → omegaImpVariable) (v :
          primesImpOmegaImpZMod A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    Pred46 S Y v y e p m →
    S.ExistsFinsetPrimesCardLe m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    Pred46 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem globalSystem22 : GlobalSystemDegreeFnFinsetPrimes18 := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine globalSystem83 S _ _ _ _ (globalSystem9 S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (fintypeDecidable27 _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def GlobalSystemDegreeFnFinsetPrimes9 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (h9 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.fn268, LipschitzWith 1 (h9 P)) → (∀ P ∈ S.fn268, ∀ x, A.pushforwardEqRes P (f x) = h9 P (A.pushforwardEqRes P
        x)) →
    Pred46 S Z w y e p m → Pred46 S Z (fun P E => h9 P (w P E)) (f y) e p m

theorem globalSystem13 : GlobalSystemDegreeFnFinsetPrimes9 := by
  intro A d n S σ _ _ Z w y e p m f h9 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h6 E hE)

def GlobalSystemDegreeFnFinsetPrimes30 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (w' : primesImpOmegaImpZMod A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    Pred46 S Z w y e p m → Pred46 S Z w' y' e' p m' → S.Pred65 y → S.Pred65 y' →
    Pred46 S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.sqrtMulField) p (m + m' + S.mulThresholdAdd)

theorem globalSystem44 : GlobalSystemDegreeFnFinsetPrimes30 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine globalSystem83 S _ _ _ _ (globalSystem9 S _ _ _ _ (globalSystem9 S _ _ _ _ h h')
    (globalSystem89 S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, dist_dist2 (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') (w P E) (w' P E),
    dist_triangle (A.pushforwardEqRes P (y ⊞₂ y')) (A.pushforwardEqRes P y ⊞₂ A.pushforwardEqRes P y') (w P E ⊞₂ w' P E)]

def GlobalSystemDegreeFnFinsetPrimes27 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) (w' : primesImpOmegaImpZMod A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    Pred46 S Z w y e p m → Pred46 S Z w' y' e' p m' → S.Pred65 y → S.Pred65 y' → EqGtExists S Z p m'' →
    m + m' + m'' + S.mulThresholdAdd < S.fn268.card →
    ∃ P ∈ S.fn268, ∃ E, IsUniform
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.sqrtMulField

theorem globalSystem64 : GlobalSystemDegreeFnFinsetPrimes27 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' eqGt5 hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := globalSystem19 S _ _
    (globalSystem9 S _ _ _ _ (globalSystem9 S _ _ _ _ (globalSystem9 S _ _ _ _ h h') eqGt5)
      (globalSystem89 S y y' hy hy')) hlt
  have h8 : dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') ≤ dist y y' := by
    simpa using (GlobalSystem.pushforwardEq P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') (w' P E),
    dist_triangle4 (A.pushforwardEqRes P y) (w P E) (w' P E) (A.pushforwardEqRes P y'), dist_comm (w P E) (A.pushforwardEqRes P y),
    dist_comm (w' P E) (A.pushforwardEqRes P y')]

end ExplicitBounds2.NSEqGtExists
