import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone CoreLib.ModP.NSAux16

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ}

private theorem addMul_one_eq_gt {m : ℕ} (E₁ E₂ : Omega → ZMod m) : addMul E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [addMul]

private theorem addMul_zero_eq {m : ℕ} (E₁ E₂ : Omega → ZMod m) : addMul E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [addMul]

private theorem isUniform_pDigit_zero_comp_and_isUniform_divZ {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    IsUniform (pDigit p 0 ∘ L) ∧ IsUniform (divZModPow p j ∘ L) ∧ Indep (pDigit p 0 ∘ L) (divZModPow p j ∘ L) :=
  isUniform_paired_iff_isUniform.1 (isUniform_comp hL (bijective_zMod_pow_add_one_eq_gt j))

private theorem eqvIs_pre {c : ℝ≥0} {x : OmegaImpZMod W j} (hx : EqvIsUniformImp x) : EqvIsUniformImp (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ hL
  · simp only [pre]
    rw [smulEqSmul, smul_comm, smul_ofRV_eq_ofRV g e.1, hx.eqv g _ L₁]
    rfl
  · exact (projAbs_eq_projAbs_and ind ((inPolar_ofRV3 e.1).smul c) ((zeroZero_abs_dependsOnRV_and _).1.smul c _ (dependsOnRV_ofRV e.1)) (hx.eqv.dependsOnRV L₁)).2
      (hx.inPolar _ L₁)

omit [W.IsDense] in
private theorem zMod_pow_eq_gt (c : ℝ≥0) : EqvIsUniformImp fun E : Omega → ZMod (p ^ j) => c • ofRV W E :=
  ⟨fun g E hE => by rw [smul_comm, smul_ofRV_eq_ofRV g hE.1], fun _ hE => (inPolar_ofRV3 hE.1).smul c⟩

omit [W.IsDense] in
private theorem pre_omega_imp_zMod (c : ℝ≥0) {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    pre c (fun E : Omega → ZMod (p ^ j) => c • ofRV W E) L = c • ofRV W L := by
  have split : ofRV W L = ofRV W (pDigit p 0 ∘ L) ⊞₂ ofRV W (divZModPow p j ∘ L) :=
    (ofRV_eq_ofRV3 (fun _ _ e => (bijective_zMod_pow_add_one_eq_gt j).1 e) (factorsThru (fun y => (pDigit p 0 y, divZModPow p j y)) L)).trans
      (ofRV_paired_eq_ofRV (isUniform_pDigit_zero_comp_and_isUniform_divZ hL).2.2).1
  simp only [pre]
  rw [split, smul_eq_smul]

private theorem pre2 (h6 : FactPrimeNeZero25) {c : ℝ≥0} {x x' : OmegaImpZMod W j} (hx : EqvIsUniformImp x) (hF : Le x fun E => c • ofRV W E)
    (hx' : EqvIsUniformImp x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := h6 hx hF hx' L L' hL 1
  have zero := h6 hx hF hx' L L' hL 0
  rw [addMul_one_eq_gt, addMul_one_eq_gt, h _ _ (isUniform_paired_comp hL (cardDiv_divZ j) (cardDiv_divZ j))] at one
  rw [addMul_zero_eq, addMul_zero_eq] at zero
  rw [one, zero]

theorem factPrime131 (f3 : FactPrimeNeZero25) : FactPrimeNeZero20 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨eqvIs_pre hx, fun L L' hL => ?_, fun x' hx' h => pre2 f3 hx hF hx' h⟩
  have := pre2 f3 hx hF (zMod_pow_eq_gt c) hF L L' hL
  rwa [pre_omega_imp_zMod c (isUniform_paired_iff_isUniform.1 hL).2.1] at this

end Arithmetic2.E.NSIsUniformP
