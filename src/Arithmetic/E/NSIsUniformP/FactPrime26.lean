import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.ZModSymmComp
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

private theorem eqvIs_add_one {x : OmegaImpZMod W j} (hx : EqvIsUniformImp x) : EqvIsUniformImp (x.up (j + 1)) :=
  ⟨hx.eqv.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j)), fun _ hE => hx.inPolar _ (hE.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j)))⟩

private theorem ofRVP_eq_pre_one (x : OmegaImpZMod W j) : ofRVPDigitZero x = pre 1 x := funext fun L => by simp [ofRVPDigitZero, pre]

private theorem ofRVP_add_one_add (x : OmegaImpZMod W j) : (ofRVPDigitZero x).up (j + 1 + 1) = ofRVPDigitZero (x.up (j + 1)) := funext fun L => by
  have low : pDigit p 0 ∘ truncMod p (j + 1) ∘ L = pDigit p 0 ∘ L := funext fun ω => pDigit_truncMod_eq_pDigit (by omega) (by omega) _
  have high : divZModPow p j ∘ truncMod p (j + 1) ∘ L = truncMod p j ∘ divZModPow p (j + 1) ∘ L :=
    funext fun ω => (NSAux16.truncMod_divZ_eq_divZ (Nat.le_succ j) _).symm
  simp only [OmegaImpZMod.up, ofRVPDigitZero, low, high]

theorem factPrime102 (f3 : FactPrimeNeZero25) (f4 : FactPrimeNeZero20) : FactPrimeNeZero9 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨x2, x3, h6⟩, ⟨lx, x4, lq⟩, split⟩ := h
  have one : ∀ {k} {y : OmegaImpZMod W k}, Le y (ofRV W) → Le y fun E => (1 : ℝ≥0) • ofRV W E := fun hy => by simpa using hy
  have h8 := f4 x2 (one lx)
  have h9 := f4 x3 (one x4)
  have aux367 := f4 h6 lq
  have nu := eqvIs_add_one x3
  refine ⟨⟨ofRVP_eq_pre_one x ▸ h8.1, ofRVP_eq_pre_one x' ▸ h9.1, aux367.1⟩, ⟨?_, ?_, aux367.2.1⟩, ?_⟩
  · rw [ofRVP_eq_pre_one]
    simpa using h8.2.1
  · rw [ofRVP_eq_pre_one]
    simpa using h9.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : IsUniform (paired (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂))) :=
    (NSAux16.isUniform_comp hA ((bijective_zMod_pow_add_one_eq_gt (j + 1)).prodMap (bijective_zMod_pow_add_one_eq_gt (j + 1)))).comp
      (cardDiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := isUniform_paired_iff_isUniform.1 all
  have i1 : Indep (paired (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂))) Z :=
    hi.mono (NSAux16.factorsThru (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((pDigit p 0 a.1, pDigit p 0 a.2), (divZModPow p (j + 1) a.1, divZModPow p (j + 1) a.2))) (paired A₁ A₂)) fun _ _ e => e
  have h10 := indep6 hNB i1
  have x5 := NSLam.indep7 i1 (NSLam.factorsThru_paired _ _)
  have f5 : FactorsThru (divZModPow p (j + 1) ∘ A₁) (paired (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have f6 : FactorsThru (divZModPow p (j + 1) ∘ A₂) (paired (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h11 : ∀ (y : OmegaImpZMod W (j + 1)), EqvIsUniformImp y → ∀ s : ℤ,
      DependsOnRV (paired (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂)) Z) (y (addMul (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hB s)).1).mono (factorsThru_addMul f5 f6 s)
  have x6 := (nu.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 hB).2.1).mono f6
  have h14 : ∀ v, DependsOnRV (paired (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (NSLam.factorsThru_paired _ _)
  have h15 : ∀ v : Fin 3, DependsOnRV (paired (paired (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂)) Z)
      ((l • x (addMul (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂) (zeroDefGe v)) ⊞₂ l • x'.up (j + 1) (divZModPow p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => dependsOnRV2 (dependsOnRV2 (dependsOnRV_smul2 (h11 x x2 _) l) (dependsOnRV_smul2 x6 l)) (h14 v)
  have label : ∀ v : Fin 3, (l • ofRVPDigitZero x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (ofRVPDigitZero x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • ofRV W (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) ⊞₂
        ((l • x (addMul (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂) (zeroDefGe v)) ⊞₂ l • x'.up (j + 1) (divZModPow p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [ofRVP_add_one_add, ofRVP_eq_pre_one, ofRVP_eq_pre_one, ← smul_eq_smul, f3 x2 (one lx) nu A₁ A₂ hA, one_smul, smul_eq_smul, smul_eq_smul]
    exact (dist_eq_dist_and_eq h10 ((inPolar_ofRV3 hN.1).smul l) (dependsOnRV_smul2 (dependsOnRV_ofRV hN.1) l)
      (dependsOnRV2 (dependsOnRV_smul2 (h11 x x2 _) l) (dependsOnRV_smul2 x6 l)) (h14 v)).2.symm
  have h16 : (fn295 θ fun v => (l • ofRVPDigitZero x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (ofRVPDigitZero x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • ofRV W (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) ⊞₂ fn295 θ fun v =>
        (l • x (addMul (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂) (zeroDefGe v)) ⊞₂ l • x'.up (j + 1) (divZModPow p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have Pred41 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [fn295, eqGt_eq_gt_smul_ofRV_eq_ge (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hN h10 h15 l 6, Nat.cast_ofNat,
      zero_smul_ofRV_powMul hN h10 (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) h15 6) weight, Pred41]
  have h17 : (pre R q (addMul A₁ A₂ 6) ⊞₂ R • (ofRVPDigitZero x').up (j + 1 + 1) A₂) ⊞₂ fn295 θ c =
      R • ofRV W (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) ⊞₂
        ((q (addMul (divZModPow p (j + 1) ∘ A₁) (divZModPow p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (divZModPow p (j + 1) ∘ A₂)) ⊞₂ fn295 θ c) := by
    have rescaleByOneDiv : R • ofRVPDigitZero (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [ofRVPDigitZero, pre, smul_eq_smul]
    rw [ofRVP_add_one_add, rescaleByOneDiv, f3 h6 lq (NSFn2.eqvIs_eq_gt_smul2 nu R) A₁ A₂ hA 6]
    exact (dist_eq_dist_and_eq h10 ((inPolar_ofRV3 hN.1).smul R) (dependsOnRV_smul2 (dependsOnRV_ofRV hN.1) R)
      (dependsOnRV2 (h11 q h6 6) (dependsOnRV_smul2 x6 R)) (dependsOnRV4 hp h10.2.1 h14 θ)).2.symm
  rw [h16, h17]
  exact (pow_le_pow_left₀ dist_nonneg (NSIsValid.dist_le_dist3 _ _ _) 2).trans (split _ _ Z c hB x5 hc)

end Arithmetic2.E.NSIsUniformP
