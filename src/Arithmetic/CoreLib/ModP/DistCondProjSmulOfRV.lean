module

public import Arithmetic.CoreLib.ModP.ExistsOmegaImp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : TowerConstants2 W n lam η} {yh : (Omega → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : IsUniformPairedImp δ₁ yh fun E => lam.toNNReal • ofRV W E)
    (almostAll_add_eq_gt : ∀ E E', IsUniform (paired E E') → dist (c • T.G j E' ⊞₂ yh (addMul E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : Omega → ZMod (p ^ n), IsUniform E → IsUniform E' → nrm (lam.toNNReal • ofRV W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, IsUniform E → nrm (projAbsRenSmul (yh E)) ≤ ν) :
    IsUniformPairedImp (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨x2, x6, h6⟩ := isUniform_paired_iff_isUniform.1 hu
  obtain ⟨x7, h9, x8⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n)) hu.1
  obtain ⟨E', h8, x9⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n)) (hu.1.paired h9.1)
  have i₀ : Indep E₀ x7 := (indep4 x8 (factorsThru_paired _ _)).symm
  have fL : ∀ A B : Omega → ZMod (p ^ n), FactorsThru (addMul A B p) (paired A B) := fun A B => by unfold addMul; tac4
  obtain ⟨h10, x10⟩ : IsUniform (addMul E₀ x7 p) ∧ Indep (addMul E₀ x7 p) x7 := shift x6 i₀ (by tac4)
  set l := lam.toNNReal
  have eqvIsEqvIsEqvIs := T.eqvIs3 j hj.le
  have h11 : ∀ {L}, IsUniform L → InPolar (c • T.G j L) := fun hL => (eqvIsEqvIsEqvIs.inPolar _ hL).smul c
  have h14 : ∀ {L}, IsUniform L → DependsOnRV L (c • T.G j L) := fun hL => dependsOnRV_smul eqvIsEqvIsEqvIs.eqv hL (factorsThru3 _) c
  have d4 : DependsOnRV (addMul E₀ x7 p) (l • ofRV W (addMul E₀ x7 p)) := dependsOnRV_smul2 (dependsOnRV_ofRV h10.1) l
  set x := l • ofRV W (addMul E₀ x7 p) ⊞₂ c • T.G j x7 with hx
  have fx : DependsOnRV (paired E₀ x7) x := dependsOnRV2 (d4.mono (fL _ _)) ((h14 h9).mono (factorsThru_paired _ _))
  have i1 : InPolar x := (projAbs_eq_projAbs_and x10 ((inPolar_ofRV3 h10.1).smul l) d4 (h14 h9)).2 (h11 h9)
  have h15 : condProj E₀ x = l • T.f j E₀ := T.ltGeZero j hj c hc E₀ x7 (isUniform_paired3 x6 h9 i₀)
  have step : ∀ {A A' : Omega → ZMod (p ^ n)}, IsUniform A → IsUniform A' → Indep A (paired E₀ x7) →
      Indep A' (paired (paired A E₀) x7) →
      dist (condProj (paired E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (addMul A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j x7) ⊞₂ (yh (addMul A A' p) ⊞₂ l • ofRV W (addMul E₀ x7 p)) ∧
      IsUniform (paired (addMul A A' p) (addMul E₀ x7 p)) := fun {A A'} d5 d6 iA d7 => by
    have d8 : DependsOnRV (paired (paired A E₀) x7) (yh A) := (hy.dependsOnRV d5).mono (by tac4)
    have fx' : DependsOnRV (paired (paired A E₀) x7) x := fx.mono (by tac4)
    obtain ⟨x11, iL⟩ : IsUniform (paired (addMul A A' p) (addMul E₀ x7 p)) ∧ Indep (paired (addMul A A' p) (addMul E₀ x7 p)) (paired A' x7) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * x7 ω))
        (isUniform_paired3 d5 x6 (indep4 iA (factorsThru_paired3 _ _))) (d7.eq520 (iA.eq520 i₀).1).2 (by tac4)
    refine ⟨?_, ?_, x11⟩
    · rw [← (dist_eq_dist_and_eq d7 (h11 d6) (h14 d6) d8 fx').2,
        condProj_eq_condProj4 d7 (by tac4) (h11 d6) (h14 d6) (dependsOnRV2 d8 fx'), eq70 (yh A), eq70 (yh A), ← h15]
      have := dist_condProj_paired_condProj iA.symm (factorsThru_paired3 _ _) (factorsThru3 A) fx (hy.dependsOnRV d5) i1
        (h15 ▸ ((T.eqvIs j hj).inPolar _ x6).smul l) (hD _ _ h10 h9) ((condProj_eq2 (hy.dependsOnRV d5)).symm ▸ hν A d5)
      rwa [condProj_eq2 (hy.dependsOnRV d5)] at this
    · rw [hx, eq70 (l • ofRV W _)]
      exact (dist_pow_eq_dist4 iL.symm (h11 d6) (h11 h9)
        ((projAbs_eq_projAbs_and (indep4 d7 (factorsThru_paired _ _)) (h11 d6) (h14 d6) (h14 h9)).2 (h11 h9))
        ((h14 d6).mono (factorsThru_paired3 _ _)) ((h14 h9).mono (factorsThru_paired _ _))
        ((hy.dependsOnRV (isUniform_paired_iff_isUniform.1 x11).1).mono (factorsThru_paired3 _ _)) (d4.mono (factorsThru_paired _ _))).2.2
  have i2 : Indep E (paired E₀ x7) := ((indep4 x8 (by tac4 : FactorsThru (paired E₀ E) (paired E E₀))).eq520
    h6.symm).1.symm.mono (factorsThru3 _) (by tac4)
  obtain ⟨d5, iA⟩ := shift x2 i2 (factorsThru_paired3 _ _)
  obtain ⟨d6, d7⟩ := shift h8 x9 (factorsThru_paired _ _)
  obtain ⟨a₀, b₀, x11⟩ := step x2 h8 i2 x9
  obtain ⟨a₁, b₁, -⟩ := step d5 d6 iA (indep4 d7 (by tac4))
  have h16 := (dist_le_dist3 _ _ x).trans (almostAll_add_eq_gt E E' (isUniform_paired3 x2 h8 (indep4 x9 (by tac4)).symm))
  have h17 := (dist_le_dist3 _ _ x).trans (almostAll_add_eq_gt _ _ (isUniform_paired3 d5 d6 (indep4 d7 (by tac4)).symm))
  have flat := T.le15 j hj.le _ _ (isUniform_paired3 h8 h9 (indep4 x9 (factorsThru_paired _ _)))
  rw [b₀] at h16
  rw [b₁, ← smul_eq_smul, flat, smul_eq_smul, show addMul (fun ω => E ω + E₀ ω) (fun ω => E' ω + x7 ω) p =
    fun ω => addMul E E' p ω + addMul E₀ x7 p ω from funext fun ω => by simp only [addMul]; ring] at h17
  have mid := (dist_le_dist (c • T.G j E' ⊞₂ c • T.G j x7) _ _).trans (up _ _ x11)
  have one3 := (dist_condProj_le_dist (paired E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le h17) mid) h16))
  have part : FactorsThru (paired E₀ E) (paired E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [condProj_eq_condProj (Z' := paired E₀ E) (by tac4) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ one3) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : Lam s n C₀ p) {T : TowerConstants2 W n s.lam s.invPow} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (Omega → ZMod q) → W.M.F} (hS : Struct49 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h9 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : Omega → ZMod (p ^ n), IsUniform E → IsUniform E' → nrm (ρ • T.q j E ⊞₂ s.eq24 • ofRV W E') ≤ D)
    (hν : ∀ E : Omega → ZMod (p ^ n), IsUniform E → nrm (projAbsRenSmul (existsOmegaImp s.eq24 ρ yo E)) ≤ ν) :
    IsUniformPairedImp (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.eq24 • T.G (j + 1) E) (existsOmegaImp s.eq24 ρ yo) :=
    fun E' E hu => by
  obtain ⟨h8, x2, h6⟩ := isUniform_paired_iff_isUniform.1 hu
  obtain ⟨X, x3, iX⟩ := isUniform_and_indep_of_exists_omega (ZMod q) hu.1
  have h10 := isUniform_paired3 x3 x2 (indep4 iX (factorsThru_paired _ _))
  obtain ⟨B, x6, arg50⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n)) (h8.1.paired h10.1)
  have eqvIsEqvIsEqvIs := T.ltEqvIs j hj
  have x4 := isUniform_eq_gt_sub_toInt h10
  set x7 := fn210 X fun ω => -toInt E ω with f3
  have f4 : FactorsThru x7 (paired X E) := by rw [f3]; tac4
  have step : ∀ {B₁ A : Omega → ZMod (p ^ n)}, IsUniform (paired B₁ A) → Indep (paired B₁ A) (paired X E) →
      dist (condProj (paired A E) ((ρ • T.q j B₁ ⊞₂ s.eq24 • ofRV W fun ω => A ω + B₁ ω) ⊞₂ eq62 s.eq24 ρ yo X E))
        (s.eq24 • T.G (j + 1) A ⊞₂ existsOmegaImp s.eq24 ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.eq24 • ofRV W fun ω => A ω + B₁ ω) ⊞₂ eq62 s.eq24 ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo x7) ⊞₂ s.eq24 • ofRV W (paired (fun ω => A ω + B₁ ω) X) := fun {B₁ A} x8 h11 => by
    obtain ⟨x9, d5, i₁⟩ := isUniform_paired_iff_isUniform.1 x8
    obtain ⟨uS, h14⟩ := shift d5 i₁.symm (factorsThru3 B₁)
    have x10 := (eqvIsEqvIsEqvIs.inPolar _ x9).smul ρ
    have x11 := (inPolar_ofRV3 (W := W) uS.1).smul s.eq24
    have d6 : DependsOnRV (paired B₁ A) (ρ • T.q j B₁) := dependsOnRV_smul eqvIsEqvIsEqvIs.eqv x9 (factorsThru_paired3 _ _) ρ
    have d4 : DependsOnRV (paired B₁ A) (s.eq24 • ofRV W fun ω => A ω + B₁ ω) := dependsOnRV_smul eqv_ofRV_omega_imp uS (by tac4) _
    have i1 := (projAbs_eq_projAbs_and h14.symm x10 (dependsOnRV_smul eqvIsEqvIsEqvIs.eqv x9 (factorsThru3 _) ρ) (dependsOnRV_smul2 (dependsOnRV_ofRV uS.1) s.eq24)).2 x11
    constructor
    · have e := aux_eq_condProj_smul (eqv_smul eqvIsEqvIsEqvIs.eqv ρ) s.eq24 (isUniform_paired3 d5 x9 i₁.symm)
      obtain ⟨n₄, x12⟩ := T.ltGeZeroOneLe j hj ρ hρ A d5
      have e' := existsOmega_eq_condProj s.eq24 ρ hS.eqv h10
      have := dist_condProj_paired_condProj h11 (factorsThru_paired _ _) (factorsThru_paired _ _) (dependsOnRV2 d6 d4) (dependsOnRV_paired2 s.eq24 ρ hS.eqv h10) i1 (e ▸ n₄)
        (hD _ _ x9 uS) (e' ▸ hν E x2)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((dist_le_dist3 _ _ _).trans (Real.le_sqrt_of_sq_le x12)))
    · rw [eq62, ← (dist_pow_eq_dist4 h11 x10 x11 i1 d6 d4 (dependsOnRV_smul hS.eqv x4 f4 ρ)
        (dependsOnRV_smul eqv_ofRV_omega_imp x3 (factorsThru_paired3 _ _) _)).2.2, (ofRV_paired_eq_ofRV (h11.mono (by tac4) (factorsThru_paired3 _ _))).1, smul_eq_smul,
        smul_eq_smul]
  have i₀ : Indep (paired B E') (paired X E) := (arg50.eq520 (iX.eq520 h6).2).1
  have u₀ := isUniform_paired3 x6 h8 (indep4 arg50 (factorsThru_paired3 _ _))
  obtain ⟨u₁, i₁⟩ : IsUniform (paired (fun ω => B ω + (zModDefOmega _ (toInt X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (paired (fun ω => B ω + (zModDefOmega _ (toInt X) ω - E ω)) fun ω => E' ω + E ω) (paired X E) :=
    shift (f := fun ω => (zModDefOmega _ (toInt X) ω - E ω, E ω)) u₀ i₀ (by tac4)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_eq : ofRV W (paired (fun ω => (E' ω + E ω) + (B ω + (zModDefOmega _ (toInt X) ω - E ω))) X) =
      ofRV W (paired (fun ω => E' ω + B ω) X) := by
    refine ofRV_eq_ofRV3 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [paired, Prod.mk.injEq, zModDefOmega, toInt] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : FactorsThru (paired E' E) (paired (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have i2 : Indep B x7 := indep4 arg50 (factorsThru2 f4 (factorsThru_paired _ _))
  have field98 := hS.field98 x7 x4 B x6 i2
  have wrap := (prOf_eq_gt_ne3 x3 (V := fun ω => -toInt E ω) (indep4 iX (by tac4)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using abs_toInt_abs_le2 E ω).trans h9
  have dq := imp2 h.le232 h.log_card_zMod_pow_le eqvIsEqvIsEqvIs.eqv (le_iff_le3.1 (T.field141 j hj)) (isUniform_paired_iff_isUniform.1 u₁).1
    (shift (f := fun ω => ((x7 ω).val : ZMod (p ^ n))) x6 i2 (by tac4)).1
    ((prOf_le_prOf fun ω x5 hw => x5 (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, toInt_zMod_eq] at this
      rw [zModDefOmega, sub_eq_add_neg, ← this, toInt, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.fn71 3, h.fn71 4])))
  have one3 : dist (ρ • (T.q j (fun ω => B ω + (zModDefOmega _ (toInt X) ω - E ω)) ⊞₂ yo x7) ⊞₂
      s.eq24 • ofRV W (paired (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo x7) ⊞₂ s.eq24 • ofRV W (paired (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (dist_le_dist3 _ _ _).trans ?_
    rw [MetricCone.dist_smul_eq_mul_dist]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((dist_le_dist3 _ _ _).trans dq) field98).trans ?_)) ρ.coe_nonneg
    linarith [h.mul_pow_le_one h.lam_le_upperEnd_invPow.2]
  rw [b₀] at a₀
  rw [b₁, statement_eq, condProj_eq_condProj (Z' := paired E' E) (by tac4) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((dist_condProj_le_dist _ _ _).trans one3)) a₀).trans_eq (by ring))

theorem dist_condProj_smul_ofRV (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : OneOmegaImp T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : Omega → ZMod q} {X' : Omega → ZMod q'} {E : Omega → ZMod (p ^ n)}
    (x3 : IsUniform X) (x2 : IsUniform E) (hi : Indep X (paired E X')) (hat : prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (condProj X' (ρ • yo X ⊞₂ s.eq24 • ofRV W (fn210 X (toInt X')))) (existsOmegaImp s.eq24 ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨x4, x6⟩ := isUniform_and_indep (V := toInt X') x3 hi (by tac4)
  have x7 := isUniform_paired3 x4 x2 (indep4 x6 (factorsThru_paired3 _ _))
  have f3 : FactorsThru X (paired (fn210 X (toInt X')) X') := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq, fn210, toInt] at e
    simpa [e.2] using e.1
  rw [existsOmega_eq_condProj s.eq24 ρ hS.eqv x7, ← condProj_eq_condProj2 x6 (factorsThru_paired3 _ _) (dependsOnRV_paired2 s.eq24 ρ hS.eqv x7),
    ← condProj_eq_condProj2 x6 (factorsThru_paired _ _) (dependsOnRV2 (dependsOnRV_smul hS.eqv x3 f3 ρ) (dependsOnRV_smul eqv_ofRV_omega_imp x4 (factorsThru_paired3 _ _) _))]
  refine (dist_condProj_le_dist _ _ _).trans ((dist_le_dist3 _ _ _).trans ?_)
  rw [MetricCone.dist_smul_eq_mul_dist]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : Omega → ℤ := fun ω => if E ω = zModDefOmega _ (toInt X') ω then toInt X' ω - toInt E ω else 0 with hV
  have f4 : FactorsThru V (paired E X') := by rw [hV]; tac4
  have one := hP.one X V x3 (indep4 hi f4) fun ω => by
    have h₁ : (toInt E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast toInt_le E ω
    have h₂ := toInt_le X' ω
    have h₃ := zero_le_toInt E ω
    have h₄ := zero_le_toInt X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, toInt_zMod_eq, e, zModDefOmega, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := imp2 h.le232 hq hS.eqv hS.up (isUniform_and_indep x3 hi f4).1 (isUniform_eq_gt_sub_toInt x7)
    ((prOf_le_prOf fun ω x5 e => x5 (by simp only [fn210, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (fn210 (fn210 X (toInt X')) fun ω => -toInt E ω)) (yo (fn210 X V)),
    h.mul_pow_le_one h.lam_le_upperEnd_invPow.2]

end CoreLib.ModP.NSLam
