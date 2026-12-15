import Arithmetic.ExplicitBounds.NSEqGtExists.SumMulEqMin

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.NSAbsFinEq MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ}

def ExistsFinsetCoordIdx (I : Finset CoordIdx) (g : RenamingGroup) : Prop := ∃ K : Finset CoordIdx, Disjoint I K ∧ Renaming g.1 K

def ExistsFinsetEqGtExistsOmega (S : FinsetPrimesMem d n) (I : Finset CoordIdx) (y : A.M.F) (e m : ℝ) : Prop :=
  S.ExistsFinsetPrimesCardLe m fun P => ∃ (Γ : Type) (E : Omega → Γ) (w : (A.res P).M.F), Indep E (ModP.coordsOn I) ∧
    (∀ h : RenamingGroup, permute h E = E → h • w = w) ∧ dist (A.pushforwardEqRes P y) w ≤ e

def EqGtImp (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → omegaImpVariable) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.ExistsFinsetPrimesCardLe m fun P => ∀ E : σ → Omega → ZMod ((P : ℕ) ^ n), IsUniformEqGt ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : RenamingGroup, (∀ α, permute h (E α) = E α) → h • w = w) ∧ dist (A.pushforwardEqRes P y) w ≤ e

def ExistsFinsetEqGt (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset CoordIdx)
    (F : σ → omegaImpVariable) (g : RenamingGroup) (p m : ℝ) : Prop :=
  S.ExistsFinsetPrimesCardLe m fun P => ∃ E : σ → Omega → ZMod ((P : ℕ) ^ n), IsUniformEqGt ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => permute g⁻¹ (E α) ω) (ModP.coordsOn I)

structure Imp3 (S : FinsetPrimesMem d n) (I : Finset CoordIdx) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.Pred65 y → S.Pred65 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : RenamingGroup) (y : A.M.F), ExistsFinsetCoordIdx I g → S.Pred65 y → Φ y - a' * nrm y.average2 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.Pred65 y → Φ y ≤ a * nrm y.average2

def OmegaImpFinset : Prop :=
  ∀ {Γ : Type} (E : Omega → Γ) (I K K' : Finset CoordIdx) (g : RenamingGroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset CoordIdx) : Set CoordIdx) → ModP.ExistsImpPerm g K K' →
      Indep E (ModP.coordsOn I) →
    Indep (permute g E) E ∧ Indep (ModP.paired (permute g E) E) (ModP.coordsOn I)

def MetricSpaceMulActionRenamingGroup : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] {Γ : Type} (E : Omega → Γ)
    (w : X) (g g' : RenamingGroup), (∀ h : RenamingGroup, permute h E = E → h • w = w) → Indep (permute g E) E →
    Indep (permute g' E) E → dist w (g • w) = dist w (g' • w)

def GlobalSystemRangeStepImp : Prop :=
  ∀ {A : GlobalSystem} (y : A.M.F), A.RangeStepFinite y → ∀ N : Finset CoordIdx, ∃ (g : RenamingGroup)
    (N' : Finset CoordIdx), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * nrm y.average2 ^ 2 ∧
    ∀ {Γ : Type} (E : Omega → Γ), DependsOn E (N : Set CoordIdx) → DependsOn (permute g E) (N' : Set CoordIdx)

def GlobalSystemDegreeFnFinsetPrimes41 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (I : Finset CoordIdx) (y : A.M.F) (e m : ℝ),
    S.Pred65 y → ExistsFinsetEqGtExistsOmega S I y e m → 0 ≤ e → m + 2 * S.mulThresholdAdd < S.fn268.card →
    ∃ g : RenamingGroup, ExistsFinsetCoordIdx I g ∧ nrm (y ⊞₂ g • y).average2 ≤ Real.sqrt 2 * nrm y.average2 + (4 * e +
        S.sqrtMulField) ∧
      ExistsFinsetEqGtExistsOmega S I (y ⊞₂ g • y) (2 * e + S.sqrtMulField) (m + S.mulThresholdAdd)

def Pred47 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (I : Finset CoordIdx) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    Imp3 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.mulThresholdAdd → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.RangeStepFinite y → ProjLine.IntegralIn y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.field9 →
      2 ^ j * (D + 2 * S.field105 * (S.field9 : ℝ) ^ 2) ≤ S.threshold → ExistsFinsetEqGtExistsOmega S I y
          e m → 0 ≤ e →
      m + 2 * j * S.mulThresholdAdd < S.fn268.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * nrm y.average2 + 4 * j * (a + 2 * a') * (e +
          S.sqrtMulField) + μ

def GlobalSystemDegreeFnFinsetPrimesFinset : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (I : Finset CoordIdx) (y : A.M.F) (e m e' m'
      : ℝ),
    ExistsFinsetEqGtExistsOmega S I y e m → e ≤ e' → m ≤ m' → ExistsFinsetEqGtExistsOmega S I y e' m'

def FintypeDecidableEqNeZeroImpFinset : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → omegaImpVariable) (I I' : Finset
      CoordIdx)
    (E₀ : σ → Omega → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CoordIdx)) → Disjoint I I' →
    IsUniformEqGt q V E₀ p →
      ∃ E : σ → Omega → ZMod q, IsUniformEqGt q V E p ∧ Indep (fun ω α => E α ω) (ModP.coordsOn I)

def GlobalSystemDegreeFnFinsetPrimes38 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset CoordIdx) (F : σ → omegaImpVariable) (g : RenamingGroup) (y : A.M.F) (e p m m' : ℝ), EqGtImp S F y e p m
        →
    ExistsFinsetEqGt S I F g p m' → ExistsFinsetEqGtExistsOmega S I (g⁻¹ • y) e (m + m')

def GlobalSystemDegreeFnFinsetPrimes32 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → omegaImpVariable) (Z : τ → omegaImpVariable) (w :
        NSEqGtExists.primesImpOmegaImpZMod A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    NSEqGtExists.Pred46 S Z w y e p m → NSEqGtExists.MemRenamingGroupIsUniform S w → S.ExistsFinsetPrimesCardLe m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    EqGtImp S F y e p (m + m')

def GlobalSystemDegreeFnFinsetPrimes29 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → omegaImpVariable) (y y' : A.M.F) (e e' p m m' : ℝ), EqGtImp S F y e p m → EqGtImp S F y' e' p
        m' →
    S.Pred65 y → S.Pred65 y' → EqGtImp S F (y ⊞₂ y') (e + e' + S.sqrtMulField) p (m + m' +
        S.mulThresholdAdd)

def GlobalSystemDegreeFnFinsetPrimes28 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → omegaImpVariable) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), EqGtImp S F y e p m →
    EqGtImp S F (ξ • y) (ξ * e) p m

def GlobalSystemDegreeFnFinsetPrimes10 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → omegaImpVariable) (y y' : A.M.F) (e e' p m : ℝ), EqGtImp S F y e p m → dist y' y ≤ e' →
    EqGtImp S F y' (e + e') p m

def GlobalSystemDegreeFnFinsetPrimes15 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → omegaImpVariable) (y : A.M.F) (e p m e' p' m' : ℝ), EqGtImp S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    EqGtImp S F y e' p' m'

def GlobalSystemDegreeFnFinsetPrimes37 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → omegaImpVariable) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : CoreLib.RFiltration.Struct34 φ), LipschitzWith 1
        φ →
    EqGtImp S F y e p m → EqGtImp S F (CoreLib.RFiltration.comp φ hφ y) e p m

def OmegaImpAndMetricSpace : Prop :=
  OmegaImpFinset ∧ MetricSpaceMulActionRenamingGroup ∧ GlobalSystemRangeStepImp ∧ GlobalSystemDegreeFnFinsetPrimes41 ∧ Pred47 ∧ GlobalSystemDegreeFnFinsetPrimesFinset ∧
    FintypeDecidableEqNeZeroImpFinset ∧ GlobalSystemDegreeFnFinsetPrimes38 ∧ GlobalSystemDegreeFnFinsetPrimes32 ∧ GlobalSystemDegreeFnFinsetPrimes29 ∧ GlobalSystemDegreeFnFinsetPrimes28 ∧ GlobalSystemDegreeFnFinsetPrimes10 ∧
    GlobalSystemDegreeFnFinsetPrimes15 ∧ GlobalSystemDegreeFnFinsetPrimes37

end ExplicitBounds2.NSEqGtImp
