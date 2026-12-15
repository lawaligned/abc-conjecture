module

public import Arithmetic.CoreLib.ModP.PermuteOmitNeZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone NSLam NSIsValid

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {Γ Δ : Type} {n : ℕ}

theorem Struct49.imp2 {lam η : ℝ} {T : TowerConstants2 W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo f4 : (Omega → ZMod q) → W.M.F}
    (h : Struct49 T j δ yo) (h' : Eqv f4) {X : Omega → ZMod q} (hX : IsUniform X) (hd : dist (yo X) (f4 X) ≤ e) :
    Struct49 T j (δ + 2 * e) f4 := by
  have all : ∀ X', IsUniform X' → dist (yo X') (f4 X') ≤ e := fun X' hX' => (dist_eq_dist4 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_le_dist3 _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.field98 X' hX' E hE hi)
      ((dist_le_dist3 _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_le_dist _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (isUniform_paired_eq_gt_add2 hE))) (h.up E E' hE)
      ((dist_le_dist _ _ _).trans (all E (isUniform_paired_iff_isUniform.1 hE).1))).trans_eq ?_)
    ring

namespace NSIsValid
variable [W.IsDense]
omit [NeZero p] in
theorem smul_condProj_smul_ofRV_eq_condProj_smul [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h14 : θ + ϱ = 3 * l) {X₀ C : Omega → Γ}
    {Z : Omega → Δ} (h₀ : IsUniform X₀) (hi : Indep X₀ Z) (hC : FactorsThru C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, DependsOnRV Z (y v))
    {g : Ren} (g₀ : permute g X₀ = X₀) (h15 : permute g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • ofRV W X₀ ⊞₂ y v) = l • ofRV W X₀ ⊞₂ y v) :
    g • condProj C (fn295 θ y) ⊞₂ ϱ • ofRV W X₀ = condProj C (fn295 θ y) ⊞₂ ϱ • ofRV W X₀ := by
  have h6 : ∀ c : ℝ≥0, DependsOnRV X₀ (c • ofRV W X₀) := dependsOnRV_smul2 (dependsOnRV_ofRV h₀.1)
  have split : (fn295 θ fun v => l • ofRV W X₀ ⊞₂ y v) = ϱ • ofRV W X₀ ⊞₂ fn295 θ y := by
    rw [fn295, eqGt_eq_gt_smul_ofRV_eq_ge (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) h₀ hi hy, Nat.cast_ofNat, ← h14, zero_smul_ofRV_powMul h₀ hi (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := smul_eq_gt_smul hp (h₀.1.paired hi.2.1) (y := fun v => l • ofRV W X₀ ⊞₂ y v)
    (fun v => dependsOnRV2 ((h6 l).mono (factorsThru_paired3 _ _)) ((hy v).mono (factorsThru_paired _ _))) θ g
  simp only [gy, split] at keep
  have part : permute g (paired X₀ C) = paired X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun h15 ω)
  have := dist_smul_condProj_le (g := g) (Z := paired X₀ C) (part ▸ by tac4) (part ▸ fun ω ω' e => ?_)
    (ϱ • ofRV W X₀ ⊞₂ fn295 θ y)
  · rw [keep, dist_self, dist_le_zero, condProj_paired_eq_condProj hi hC ((inPolar_ofRV3 h₀.1).smul ϱ) (h6 ϱ) (dependsOnRV4 hp hi.2.1 hy θ),
      smulEqSmul, h6 ϱ g g₀] at this
    rw [eq70, this, eq70]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : TowerConstants2 W n s.lam s.invPow} {κ ℓ : ℝ} (ok : IsValid (p ^ n) s.lam s.invPow (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : Struct23 s (p ^ n) q q')
include ok hj
omit hp in
theorem dist_smul_le_lam {E E' : Omega → ZMod (p ^ n)} {V : Omega → ℤ} (h : IsUniformEqGtAnd s E V) (h' : IsUniformEqGtAnd s E' V) :
    dist (s.eq24 • T.G j E) (s.eq24 • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.eq24, ok.toNNReal_eq_lam] using ok.field119.dist_le_mul5 (eqv_smul (T.eqvIs3 j hj.le).eqv s.eq24)
    ((T.field126 j hj.le).smul s.eq24) h.1 h'.1 (prOf_eq_gt_ne_le_mul_inv h h')

include hp sz
section Struct36
variable {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) (hi : Indep B.X (paired E B.Y)) {f3 : W.M.F}
  (h8 : f3 = fn295 (mulSubDiv s.invPow s.lam) fun v => s.eq24 • ofRV W (permuteOmitNeZero B (zeroDefGe v)) ⊞₂ s.eq24 • T.G j E)
include hE hi h8
theorem isUniform_mul_lam_mul (h9 : prOf (fun ω => E ω ≠ zModDefOmega _ (toInt B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : nrm (projAbsRenSmul f3) ≤ π) :
    IsUniformImpIndep (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (permuteOmitNeZero B 6)
      (fun x => (x.val : ZMod (p ^ n))) (condProj (permuteOmitNeZero B 6) f3) := by
  have h10 := factorsThru_permuteOmit B (factorsThru_paired3 B.X (paired E B.Y)) (factorsThru2 (factorsThru_paired _ _) (factorsThru_paired _ _))
  have f4 : FactorsThru E (paired B.X (paired E B.Y)) := by tac4
  have f5 : FactorsThru (zModDefOmega (p ^ n) (toInt B.X)) (paired B.X (paired E B.Y)) := by tac4
  have small : ∀ v : ℕ, v ≤ 6 →
      prOf (fun ω => addMul (zModDefOmega _ (toInt B.X)) E v ω ≠ ((permuteOmitNeZero B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v fn94 => by
    have := sz.prOf_eq_gt_addMul_ne_zMod_toInt B (prOf_eq_zero4 (A := fun ω => zModDefOmega (p ^ n) (toInt B.X) ω ≠ _) fun _ h => h rfl).le h9 fn94
    simp only [zModDefOmega, toInt, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.zero_le48]
  have h14 := small 6 le_rfl
  rw [Nat.cast_ofNat] at h14
  refine isUniform_mul_add_mul ok hp hj (.inl rfl) (hi.1.paired hi.2.1) hE f4 f5 (c := fun v => s.eq24 • ofRV W (permuteOmitNeZero B (zeroDefGe v)))
    (fun v => dependsOnRV_smul2 ((dependsOnRV_ofRV (hi.1.permute _)).mono (h10 _)) _) (fun v L hL iL => ?_) h8 hπ (h10 6) h14
  have hf := eqv_smul (T.eqvIs j hj).eqv s.eq24
  have le := (T.ltOfRV j hj).smul s.eq24
  have lamInvPow := eq_gt_add_smul hf le hL (indep4 iL (h10 (zeroDefGe v))) fun x => (x.val : ZMod (p ^ n))
  have fn224 := ok.field119.dist_le_mul5 hf le (shift hL iL (factorsThru_addMul f5 f4 (zeroDefGe v))).1
    (shift (f := fun ω => ((permuteOmitNeZero B (zeroDefGe v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [h10 _ _ _ e]).1
    ((prOf_le_prOf fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (zeroDef_le v)))
  rw [show (s.eq24 : ℝ) = s.lam from ok.toNNReal_eq_lam] at fn224
  exact le_trans (lamInvPow ▸ dist_le_dist _ _ _) fn224

theorem isUniform_zero_existsRen_permuteOmit : IsUniformPairedImp 0 (existsRenPermute (permuteOmitNeZero B 6) (condProj (permuteOmitNeZero B 6) f3)) fun X => upperEndToNNRealDefToNNGe s.invPow s.lam • ofRV W X := by
  have h10 := factorsThru_permuteOmit B (factorsThru_paired3 B.X (paired E B.Y)) (factorsThru2 (factorsThru_paired _ _) (factorsThru_paired _ _))
  have h11 : ∀ v, IsUniform (permuteOmitNeZero B v) := fun v => (isUniform_paired_iff_isUniform.1 (sz.isUniform_paired_permuteOmit B v)).1
  have h6 : ∀ v, DependsOnRV (paired B.X (paired E B.Y)) (s.eq24 • ofRV W (permuteOmitNeZero B v)) := fun v =>
    dependsOnRV_smul2 ((dependsOnRV_ofRV (h11 v).1).mono (h10 v)) _
  have d4 : DependsOnRV (paired B.X (paired E B.Y)) (s.eq24 • T.G j E) :=
    dependsOnRV_smul2 (((T.eqvIs3 j hj.le).eqv.dependsOnRV hE).mono (by tac4)) _
  obtain ⟨X₀, h₀, i₀⟩ := isUniform_and_indep_of_exists_omega (ZMod q) (hi.1.paired hi.2.1)
  obtain ⟨g, permuteCoordOfFieldEqCoordOf, x2⟩ := permute_eq_gt_add (f := X₀) (isUniform_paired_iff_isUniform.1 (B.isUniform sz.two sz.le14)).1 (i₀.eq520 hi).2
    (factorsThru_paired3 _ _)
  have g₀ : permute g X₀ = X₀ := permute_eq3 x2 (factorsThru_paired3 _ _)
  have addOneMulDefEq : permute g E = E := permute_eq3 x2 (by tac4)
  have h14 := permute_permuteOmit_eq_gt B permuteCoordOfFieldEqCoordOf (permute_eq3 x2 (by tac4))
  have h15 : ∀ v, IsUniform (paired (permuteOmitNeZero B v) X₀) := fun v => isUniform_paired3 (h11 v) h₀ (indep4 i₀ (h10 v)).symm
  have keep := smul_condProj_smul_ofRV_eq_condProj_smul hp ok.mulSub_lam_add_upperEnd h₀ i₀ (h10 6) (fun v => dependsOnRV2 (h6 (zeroDefGe v)) d4) g₀ (h14 6) fun v => by
    rw [(dist_eq_dist_and_eq i₀ ((inPolar_ofRV3 h₀.1).smul _) (dependsOnRV_smul2 (dependsOnRV_ofRV h₀.1) _) (h6 _) d4).2, smulEqSmul, Sc.eq24, ← smul_eq_smul,
      smul_comm g, smul_comm g, smulEqSmul, smul_ofRV_eq_ofRV g h₀.1, smul_ofRV_eq_ofRV g (h11 _).1, (T.eqvIs3 j hj.le).eqv g _ hE, g₀, addOneMulDefEq, h14,
      eq70 (ofRV W X₀), ofRV_omega_imp_ofRV _ _ (h15 _), eq70 (ofRV W X₀)]
  obtain ⟨eqv, base⟩ := eqv_existsRen_and_existsRen (h11 6) (dependsOnRV_condProj (permuteOmitNeZero B 6) f3)
  refine isUniform8 eqv (eqv_smul eqv_ofRV_omega_imp _) (h15 6) ?_
  rw [← h14, existsRen_permute_eq_smul (dependsOnRV_condProj _ f3), base, h8, keep, dist_self]

theorem struct_mul_lam_mul (h9 : prOf (fun ω => E ω ≠ zModDefOmega _ (toInt B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : nrm (projAbsRenSmul f3) ≤ π) :
    Struct49 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (existsRenPermute (permuteOmitNeZero B 6) (condProj (permuteOmitNeZero B 6) f3)) := by
  have h11 := (isUniform_paired_iff_isUniform.1 (sz.isUniform_paired_permuteOmit B 6)).1
  refine ⟨(eqv_existsRen_and_existsRen h11 (dependsOnRV_condProj _ f3)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (isUniform_zero_existsRen_permuteOmit ok hp hj B sz hE hi h8 X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := permute_eq5 h11 hX'
    rw [existsRen_permute_eq_smul (dependsOnRV_condProj _ f3)]
    exact (isUniform_permute_smul (T.ltEqvIs j hj).eqv (isUniform_mul_lam_mul ok hp hj B sz hE hi h8 h9 hπ) g L hL iL).trans_eq (by ring)
  · have := ok.zeroLeLam
    have := ok.zero_le50
    positivity
end Struct36

theorem struct_mul_lam_mul_of_exists_dependsOnRV : ∃ z : W.M.F, DependsOnRV (paired B.X B.Y) z ∧
    (∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist z (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, nrm (projAbsRenSmul (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)) ≤ π →
      Struct49 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (existsRenPermute B.permuteVariableFact (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z))) := by
  have uXY := B.isUniform sz.two sz.le14
  obtain ⟨h11, x2, h14⟩ := isUniform_paired_iff_isUniform.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.omegaImpZModIsUniformImp B.Y x2
  obtain ⟨E, hE, hi, pE⟩ := isUniform_and_indep_paired (V := zModDefOmega _ (toInt B.Y)) h14.symm (by tac4) h₀
  have hat : IsUniformEqGtAnd s E (toInt B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.zero_le48])⟩
  set z := condProj (paired B.X B.Y) (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E)
  have d4 : DependsOnRV (paired B.X B.Y) z := dependsOnRV_condProj _ _
  have imp2 : ∀ E', IsUniformEqGtAnd s E' (toInt B.Y) → dist z (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' x3 => by
      have h₁ := dist_condProj_le (paired B.X B.Y) (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [smulEqSmul, dependsOnRV_smul2 (dependsOnRV_ofRV h11.1) _ g (permute_eq3 hg (factorsThru_paired3 _ _)), smul_comm g,
          (T.eqvIs3 j hj.le).eqv g _ hE]
        exact (dist_le_dist3 _ _ _).trans (dist_smul_le_lam ok hj (isUniform_permute hat uXY.1 (by tac4) hg) hat)
      have h₂ := (dist_le_dist3 (s.eq24 • ofRV W B.X) _ _).trans (dist_smul_le_lam (T := T) ok hj hat x3)
      linarith [dist_triangle_left z (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E') (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E)]
  refine ⟨z, d4, imp2, fun π hπ => ?_⟩
  set f3 := fn295 (mulSubDiv s.invPow s.lam) fun v => s.eq24 • ofRV W (permuteOmitNeZero B (zeroDefGe v)) ⊞₂ s.eq24 • T.G j E with h8
  have h15 := (isUniform_paired_iff_isUniform.1 (sz.isUniform_paired_permuteOmit B 6)).1
  have close : dist f3 (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (dist_le_sum_dist5 hp (uXY.1.paired hE.1) uXY.1 (fun v => dependsOnRV2 (dependsOnRV_smul2 ((dependsOnRV_ofRV (h11.1.permute _)).mono
      (factorsThru2 (factorsThru_permuteOmit B (factorsThru_paired3 _ _) (factorsThru_paired _ _) _) (factorsThru_paired3 _ _))) _)
      (dependsOnRV_smul2 (((T.eqvIs3 j hj.le).eqv.dependsOnRV hE).mono (factorsThru_paired _ _)) _)) (fun v => dependsOnRV_paired_smul B d4 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := imp2 _ (sz.isUniform_permute_inv_toInt B hat (zeroDefGe v))
    rwa [← _root_.dist_smul (B.g (zeroDefGe v)), smulEqSmul, smul_comm (B.g _), smul_comm (B.g _), smul_ofRV_eq_ofRV _ h11.1,
      (T.eqvIs3 j hj.le).eqv _ _ (hE.permute _), permute_inv_eq2, dist_comm] at this
  have main := struct_mul_lam_mul ok hp hj B sz hE hi.symm h8 (pE.trans p₀) ((nrm_projAbs_le_nrm_projAbs _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := eqv_existsRen_and_existsRen h15 (dependsOnRV_condProj (permuteOmitNeZero B 6) (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z))
  refine (main.imp2 eqv h15 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (eqv_existsRen_and_existsRen h15 (dependsOnRV_condProj _ f3)).2]
  exact (dist_condProj_le_dist _ _ _).trans close

end NSIsValid
end CoreLib.ModP
