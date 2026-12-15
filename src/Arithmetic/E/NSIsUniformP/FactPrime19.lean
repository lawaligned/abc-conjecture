import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid CoreLib.ModP.NSAux16 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

private theorem isUniform_paired_pDigit_zero {L L' : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform (paired L L')) :
    IsUniform (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ∧ IsUniform (paired (divZModPow p j ∘ L) (divZModPow p j ∘ L')) ∧
      Indep (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) (paired (divZModPow p j ∘ L) (divZModPow p j ∘ L')) :=
  isUniform_paired_iff_isUniform.1 ((isUniform_comp hL ((bijective_zMod_pow_add_one_eq_gt j).prodMap (bijective_zMod_pow_add_one_eq_gt j))).comp
    (cardDiv (Equiv.prodProdProdComm _ _ _ _)))

private theorem smul_ofRV_pDigit_zero [W.IsDense] (c : ℝ≥0) {L L' : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform (paired L L'))
    {x y : W.M.F} (hx : DependsOnRV (divZModPow p j ∘ L) x) (hy : DependsOnRV (divZModPow p j ∘ L') y) :
    (c • ofRV W (pDigit p 0 ∘ L) ⊞₂ x) ⊞₂ (c • ofRV W (pDigit p 0 ∘ L') ⊞₂ y) =
      c • ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := isUniform_paired_pDigit_zero hL
  obtain ⟨e, e', h6⟩ := isUniform_paired_iff_isUniform.1 low
  have hx := hx.mono (factorsThru_paired3 _ (divZModPow p j ∘ L'))
  have hy := hy.mono (factorsThru_paired (divZModPow p j ∘ L) _)
  have fn232 : c • ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) =
      c • ofRV W (pDigit p 0 ∘ L) ⊞₂ c • ofRV W (pDigit p 0 ∘ L') := by
    rw [(ofRV_paired_eq_ofRV h6).1, smul_eq_smul]
  refine ⟨?_, (dist_eq_dist_and_eq ind ((inPolar_ofRV3 low.1).smul c) (dependsOnRV_smul2 (dependsOnRV_ofRV low.1) c) hx hy).2⟩
  rw [fn232]
  exact (dist_pow_eq_dist4 ind ((inPolar_ofRV3 e.1).smul c) ((inPolar_ofRV3 e'.1).smul c) (fn232 ▸ (inPolar_ofRV3 low.1).smul c)
    (dependsOnRV_smul2 ((dependsOnRV_ofRV e.1).mono (factorsThru_paired3 _ _)) c) (dependsOnRV_smul2 ((dependsOnRV_ofRV e'.1).mono (factorsThru_paired _ _)) c) hx hy).2.2

private theorem zMod_pow_zMod_pow_of_exists_zMod (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    divZModPow p j (x + (s : ZMod (p ^ (j + 1))) * y) = divZModPow p j x + (s : ZMod (p ^ j)) * divZModPow p j y + κ (pDigit p 0 x, pDigit p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := zMod_pow_zMod_pow (p := p) j
  obtain ⟨κ₂, h₂⟩ := zMod_pow_divZ_mul (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (pDigit p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, pDigit_zero_mul_eq, truncMod_eq_castHom_pow_dvd_pow_zMod_pow (Nat.le_succ j), map_intCast]
  ring

private theorem ofRV_paired_pDigit_zero (A₁ A₂ : Omega → ZMod (p ^ (j + 1))) (s : ℤ) :
    ofRV W (paired (pDigit p 0 ∘ addMul A₁ A₂ s) (pDigit p 0 ∘ A₂)) = ofRV W (paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)) := by
  refine ofRV_eq_ofRV3 (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [paired, addMul, Prod.mk.injEq, Function.comp, pDigit_zero_add_eq, pDigit_zero_mul_eq] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem factPrime116 : FactPrimeNeZero25 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := isUniform_paired_addMul hA s
  obtain ⟨-, x2, -⟩ := isUniform_paired_pDigit_zero hL
  obtain ⟨x3, powMulAddPowAdd, -⟩ := isUniform_paired_iff_isUniform.1 x2
  obtain ⟨low, high, ind⟩ := isUniform_paired_pDigit_zero hA
  obtain ⟨-, x4, -⟩ := isUniform_paired_iff_isUniform.1 high
  obtain ⟨s₁, s₂⟩ := smul_ofRV_pDigit_zero c hL (hx.eqv.dependsOnRV x3) (hx'.eqv.dependsOnRV powMulAddPowAdd)
  obtain ⟨κ, hκ⟩ := zMod_pow_zMod_pow_of_exists_zMod (p := p) (j := j) s
  set x5 := paired (pDigit p 0 ∘ A₁) (pDigit p 0 ∘ A₂)
  set H := addMul (divZModPow p j ∘ A₁) (divZModPow p j ∘ A₂) s
  have uH : IsUniform H := (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul high s)).1
  have f3 : FactorsThru H (paired (divZModPow p j ∘ A₁) (divZModPow p j ∘ A₂)) := factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) s
  have mulAddPowAddOne : divZModPow p j ∘ addMul A₁ A₂ s = fun ω => H ω + κ (x5 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • ofRV W x5 ⊞₂ x (fun ω => H ω + κ (x5 ω)) = c • ofRV W x5 ⊞₂ x H := by
    rw [eq70, eq_gt_add_smul hx.eqv hxF uH (ind.symm.mono f3 fun _ _ e => e) κ, eq70]
  show (c • ofRV W (pDigit p 0 ∘ addMul A₁ A₂ s) ⊞₂ x (divZModPow p j ∘ addMul A₁ A₂ s)) ⊞₂
      (c • ofRV W (pDigit p 0 ∘ A₂) ⊞₂ x' (divZModPow p j ∘ A₂)) = _
  rw [s₁, s₂, ofRV_paired_pDigit_zero, mulAddPowAddOne, carry]
  exact (dist_eq_dist_and_eq ind ((inPolar_ofRV3 low.1).smul c) (dependsOnRV_smul2 (dependsOnRV_ofRV low.1) c) ((hx.eqv.dependsOnRV uH).mono f3)
    ((hx'.eqv.dependsOnRV x4).mono (factorsThru_paired _ _))).2.symm

end Arithmetic2.E.NSIsUniformP
