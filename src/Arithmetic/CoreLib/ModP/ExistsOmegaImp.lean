module

public import Arithmetic.CoreLib.ModP.LamLeUpperEndInvPow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

section Defs
variable {K : Type} [Field K] {W : FieldSystem K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (Omega → ZMod q) → W.M.F)

def eq62 (X : Omega → ZMod q) (E : Omega → ZMod P) : W.M.F := ρ • yo (fn210 X fun ω => -toInt E ω) ⊞₂ l • ofRV W X
open Classical in
def existsOmegaImp (E : Omega → ZMod P) : W.M.F :=
  if h : ∃ X : Omega → ZMod q, IsUniform (paired X E) then condProj E (eq62 l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : Omega → ZMod q} {E : Omega → ZMod P}
theorem isUniform_eq_gt_sub_toInt (hu : IsUniform (paired X E)) : IsUniform (fn210 X fun ω => -toInt E ω) :=
  let ⟨hX, _, hi⟩ := isUniform_paired_iff_isUniform.1 hu
  (isUniform_and_indep hX hi (by tac4)).1
include hy
theorem smul_eq_permute2 (hu : IsUniform (paired X E)) (g : Ren) : g • eq62 l ρ yo X E = eq62 l ρ yo (permute g X) (permute g E) := by
  rw [eq62, smulEqSmul, smul_comm, hy g _ (isUniform_eq_gt_sub_toInt hu), smul_comm, smul_ofRV_eq_ofRV g (isUniform_paired_iff_isUniform.1 hu).1.1]
  rfl
theorem dependsOnRV_paired2 (hu : IsUniform (paired X E)) : DependsOnRV (paired X E) (eq62 l ρ yo X E) :=
  dependsOnRV2 (dependsOnRV_smul hy (isUniform_eq_gt_sub_toInt hu) (by tac4) ρ) (dependsOnRV_smul eqv_ofRV_omega_imp (isUniform_paired_iff_isUniform.1 hu).1 (factorsThru_paired3 _ _) l)
theorem existsOmega_eq_condProj (hu : IsUniform (paired X E)) : existsOmegaImp l ρ yo E = condProj E (eq62 l ρ yo X E) := by
  have ex : ∃ X : Omega → ZMod q, IsUniform (paired X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (eqGt32 ex.choose_spec hu)
  have permuteCoordOfFieldEqCoordOf : permute g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have addOneMulDefEq : permute g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [existsOmegaImp, dite_eq_left ex, ← dependsOnRV_condProj E _ g addOneMulDefEq, smul_condProj_eq_condProj, smul_eq_permute2 l ρ hy ex.choose_spec, permuteCoordOfFieldEqCoordOf, addOneMulDefEq]
theorem eqv_existsOmega_omega_imp : Eqv (existsOmegaImp l ρ yo : (Omega → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isUniform_and_indep_of_exists_omega (ZMod q) hE.1
  have hu := isUniform_paired3 hX hE hi
  rw [existsOmega_eq_condProj l ρ hy hu, smul_condProj_eq_condProj, smul_eq_permute2 l ρ hy hu, existsOmega_eq_condProj l ρ hy (X := permute g X) (E := permute g E) (hu.permute g)]
theorem existsOmega_eq_condProj_paired [W.IsDense] {Γ : Type} {Z : Omega → Γ} (hu : IsUniform (paired X E)) (hi : Indep Z (paired X E)) {a : W.M.F}
    (hN : InPolar a) (ha : DependsOnRV Z a) : a ⊞₂ existsOmegaImp l ρ yo E = condProj (paired Z E) (a ⊞₂ eq62 l ρ yo X E) := by
  rw [condProj_paired_eq_condProj hi (factorsThru_paired _ _) hN ha (dependsOnRV_paired2 l ρ hy hu), existsOmega_eq_condProj l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (Omega → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : OneOmegaImp T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem dist_eq_gt_sub {Δ : Type} {X : Omega → ZMod q} {A : Omega → Δ} {V : Omega → ℤ} {E : Omega → ZMod (p ^ n)} (hX : IsUniform X)
    (hi : Indep X A) (hV : FactorsThru V A) (hE : FactorsThru E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (fn210 X fun ω => V ω - toInt E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep4 hi fun ω ω' e => by simp only [toInt, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, toInt_zMod_eq, sub_self]
  · have h₁ := zero_le_toInt E ω
    have h₂ : (toInt E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast toInt_le E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem isUniform_mul_existsOmega_omega : IsUniformPairedImp (ρ * δ) (existsOmegaImp l ρ yo : (Omega → ZMod (p ^ n)) → W.M.F) fun E => l • ofRV W E := fun E E₀ hu => by
  obtain ⟨x2, h6, x3⟩ := isUniform_paired_iff_isUniform.1 hu
  obtain ⟨X, x4, iX⟩ := isUniform_and_indep_of_exists_omega (ZMod q) hu.1
  obtain ⟨x8, x9⟩ := isUniform_and_indep (V := toInt E₀) x4 iX (by tac4)
  obtain ⟨x5, x10⟩ := shift x2 x3 (factorsThru3 E₀)
  obtain ⟨x6, x7⟩ := isUniform_and_indep (V := fun ω => -toInt E ω) x4 iX (by tac4)
  set E' := fun ω => E ω + E₀ ω with i1
  have i₀ : Indep E₀ (paired X E) := indep_paired iX x3
  have i2 : Indep (fn210 X (toInt E₀)) (paired E' E₀) := indep4 x9 (by rw [i1]; tac4)
  have i₁ : Indep E₀ (paired (fn210 X (toInt E₀)) E') := indep_paired i2 x10
  have p₀ := isUniform_paired3 x4 x2 (indep4 iX (factorsThru_paired3 _ _))
  have p₁ := isUniform_paired3 x8 x5 (indep4 i2 (factorsThru_paired3 _ _))
  have h8 := (inPolar_ofRV3 (W := W) h6.1).smul l
  have d4 : DependsOnRV E₀ (l • ofRV W E₀) := dependsOnRV_smul2 (dependsOnRV_ofRV h6.1) l
  have part : FactorsThru (paired E₀ E') (paired E₀ E) ∧ FactorsThru (paired E₀ E) (paired E₀ E') := by
    refine ⟨by rw [i1]; tac4, fun ω ω' e => ?_⟩
    simp only [paired, Prod.mk.injEq, i1] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [eq70 _ (l • ofRV W E₀), eq70 _ (l • ofRV W E₀), existsOmega_eq_condProj_paired l ρ hy p₁ i₁ h8 d4, existsOmega_eq_condProj_paired l ρ hy p₀ i₀ h8 d4,
    condProj_eq_condProj part.1 part.2]
  refine (dist_condProj_le_dist _ _ _).trans ?_
  have merge : ∀ {Y : Omega → ZMod q} {L : Omega → ZMod (p ^ n)}, IsUniform (paired Y L) → Indep E₀ (paired Y L) →
      l • ofRV W E₀ ⊞₂ eq62 l ρ yo Y L = ρ • yo (fn210 Y fun ω => -toInt L ω) ⊞₂ l • ofRV W (paired E₀ Y) := fun {Y L} hY hi => by
    rw [eq62, eq504 hi h8 d4 (dependsOnRV_smul hy (isUniform_eq_gt_sub_toInt hY) (by tac4) ρ)
      (dependsOnRV_smul eqv_ofRV_omega_imp (isUniform_paired_iff_isUniform.1 hY).1 (factorsThru_paired3 _ _) l), (ofRV_paired_eq_ofRV (indep4 hi (factorsThru_paired3 _ _))).1,
      smul_eq_smul]
  have statement_eq : ofRV W (paired E₀ (fn210 X (toInt E₀))) = ofRV W (paired E₀ X) := by
    refine ofRV_eq_ofRV3 (by tac4) fun ω ω' e => ?_
    simp only [paired, Prod.mk.injEq, fn210, toInt] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_eq]
  refine (dist_le_dist3 _ _ _).trans ?_
  rw [MetricCone.dist_smul_eq_mul_dist]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := dist_eq_gt_sub hj hP hm (V := fun ω => toInt E ω + toInt E₀ ω) (E := E') x6 x7 (by tac4) (by rw [i1]; tac4)
    (fun ω => by simp [toInt_zMod_eq, i1]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (toInt E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast toInt_le E ω
      have h₂ : (toInt E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast toInt_le E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [zero_le_toInt E ω, zero_le_toInt E₀ ω]
  convert carry using 3
  funext ω
  simp only [fn210]
  push_cast
  ring

theorem dist_smul_upperEnd_lam {E E' : Omega → ZMod (p ^ n)} (hu : IsUniform (paired E E')) :
    dist (ρ • upperEndToNNRealDefToNNGe η lam • T.G j E' ⊞₂ existsOmegaImp l ρ yo (addMul E E' p)) (ρ • upperEndToNNRealDefToNNGe η lam • T.G j E' ⊞₂ existsOmegaImp l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨x2, x5, x3⟩ := isUniform_paired_iff_isUniform.1 hu
  obtain ⟨X, x4, iX⟩ := isUniform_and_indep_of_exists_omega (ZMod q) hu.1
  have fL : FactorsThru (addMul E E' p) (paired E E') := by unfold addMul; tac4
  obtain ⟨x8, iL⟩ : IsUniform (addMul E E' p) ∧ Indep (addMul E E' p) E' := shift x2 x3 (by tac4)
  have i₀ : Indep E' (paired X E) := indep_paired iX x3
  have i₁ : Indep E' (paired X (addMul E E' p)) := indep_paired (indep4 iX (factorsThru_paired4 fL (factorsThru_paired _ _))) iL
  have p₀ := isUniform_paired3 x4 x2 (indep4 iX (factorsThru_paired3 _ _))
  have p₁ := isUniform_paired3 x4 x8 (indep4 iX fL)
  have eqvIsEqvIsEqvIs := T.eqvIs3 j hj.le
  have h6 := ((eqvIsEqvIsEqvIs.inPolar _ x5).smul (upperEndToNNRealDefToNNGe η lam)).smul ρ
  have d4 : DependsOnRV E' (ρ • upperEndToNNRealDefToNNGe η lam • T.G j E') := dependsOnRV_smul2 (dependsOnRV_smul eqvIsEqvIsEqvIs.eqv x5 (factorsThru3 _) _) ρ
  have part : FactorsThru (paired E' E) (paired E' (addMul E E' p)) := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq, addMul] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [existsOmega_eq_condProj_paired l ρ hy p₁ i₁ h6 d4, existsOmega_eq_condProj_paired l ρ hy p₀ i₀ h6 d4,
    condProj_eq_condProj (Z := paired E' (addMul E E' p)) (Z' := paired E' E) (by unfold addMul; tac4) part]
  refine (dist_condProj_le_dist _ _ _).trans ?_
  have merge : ∀ {L : Omega → ZMod (p ^ n)}, IsUniform (paired X L) → Indep E' (paired X L) →
      ρ • upperEndToNNRealDefToNNGe η lam • T.G j E' ⊞₂ eq62 l ρ yo X L =
        ρ • (yo (fn210 X fun ω => -toInt L ω) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E') ⊞₂ l • ofRV W X := fun {L} hL hi => by
    rw [eq62, (dist_eq_dist_and_eq hi h6 d4 (dependsOnRV_smul hy (isUniform_eq_gt_sub_toInt hL) (by tac4) ρ)
      (dependsOnRV_smul eqv_ofRV_omega_imp x4 (factorsThru_paired3 _ _) l)).2, smul_eq_smul, eq70 (ρ • upperEndToNNRealDefToNNGe η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (dist_le_dist3 _ _ _).trans ?_
  rw [MetricCone.dist_smul_eq_mul_dist, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨x6, x7⟩ := isUniform_and_indep (V := fun ω => -toInt E ω) x4 iX (by tac4)
  obtain ⟨powMulAddPowAdd, i₂⟩ := isUniform_and_indep (V := fun ω => -(p * toInt E' ω)) x6 x7 (by tac4)
  have two := hP.two _ E' (isUniform_paired3 x6 x5 (indep4 x7 (factorsThru_paired _ _)))
  have carry := dist_eq_gt_sub hj hP hm (V := fun ω => toInt E ω + p * toInt E' ω) (E := addMul E E' p) powMulAddPowAdd i₂ (by tac4) fL
    (fun ω => by simp [toInt_zMod_eq, addMul]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (toInt E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast toInt_le E ω
      have h₂ : (p : ℝ) * (toInt E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast toInt_le E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (toInt E' ω : ℝ) := mul_nonneg (by positivity) (zero_le_toInt E' ω)
      push_cast
      constructor <;> linarith [zero_le_toInt E ω]
  rw [show (fn210 (fn210 (fn210 X fun ω => -toInt E ω) fun ω => -(p * toInt E' ω)) fun ω => toInt E ω + p * toInt E' ω - toInt (addMul E E' p) ω) =
    fn210 X fun ω => -toInt (addMul E E' p) ω from funext fun ω => by simp only [fn210]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((dist_le_dist3 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end CoreLib.ModP.NSLam
