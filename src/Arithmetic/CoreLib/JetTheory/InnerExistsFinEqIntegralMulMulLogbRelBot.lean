module
public import Arithmetic.CoreLib.JetTheory.InPolarExistsFinAndDependsOnRV
import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : AdmissibleWtAndNot_mem p γ) {N N' : Struct50 p m}

private theorem indep3 (g : fn85 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => linFormDefOneDef ι (ModP.absEqGt g k.1) ω) (linFormDefOneDef ι (ModP.absEqGt g l)) :=
  (isUniform_paired_iff_isUniform.1 (NSImpFinSize.isUniform17 (isUniform_eq_gt_linForm3 (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace ImpImp4
include hγ

private theorem bigSum_eq_bigSum_erase_eq_gt_add {g : fn85 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.bigSumUnivFin γ ι g j = (bigSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (linFormDefOneDef ι (ModP.absEqGt g k))) ⊞₂
      S.G γ (m + 1) (j l) (linFormDefOneDef ι (ModP.absEqGt g l)) ∧
    InPolar (bigSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (linFormDefOneDef ι (ModP.absEqGt g k))) := by
  obtain ⟨ℒ, flat, sub, inPolar, -⟩ := S.inner__eq_zero_of_exists_set (E := fun k : Fin d => linFormDefOneDef ι (ModP.absEqGt g k)) (isUniform_eq_gt_linForm3 g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (linFormDefOneDef ι (ModP.absEqGt g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (inPolar _ (flat.bigSum_mem fun k _ => mem k)).1⟩
  rw [eq70, ← bigSum_insert_eq_bigSum flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), bigSumUnivFin]

private theorem condProj_oneDef_bigSum_update {g : fn85 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    condProj (oneDefEqMap ι (fn264 g j)) (S.bigSumUnivFin γ ι g (Function.update j l (j l + 1))) = S.bigSumUnivFin γ ι g j := by
  have isUniform : ∀ k : Fin d, IsUniform (linFormDefOneDef ι (ModP.absEqGt g k)) := fun k => isUniform_linForm (existsAbs_absEq g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, inPolar⟩ := S.bigSum_eq_bigSum_erase_eq_gt_add (ι := ι) (g := g) hγ hj l
  let Z₁ : Omega → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => truncMod p (j k.1) (linFormDefOneDef ι (ModP.absEqGt g k.1) ω)
  obtain ⟨fn, x2⟩ := factorsThru_oneDef_fin_eq (ι := ι) (g := g) hj
  have toPair : FactorsThru (oneDefEqMap ι (fn264 g j)) (paired Z₁ (truncMod p (j l) ∘ linFormDefOneDef ι (ModP.absEqGt g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have f3 : FactorsThru (paired Z₁ (truncMod p (j l) ∘ linFormDefOneDef ι (ModP.absEqGt g l))) (oneDefEqMap ι (fn264 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (x2 ω ω' e) k.1) (congrFun (x2 ω ω' e) l)
  have ind : Indep Z₁ (linFormDefOneDef ι (ModP.absEqGt g l)) :=
    (indep3 g l).mono (fun _ _ e => funext fun k => congrArg (truncMod p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : DependsOnRV Z₁ (bigSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (linFormDefOneDef ι (ModP.absEqGt g k))) :=
    (zeroZero_abs_dependsOnRV_and Z₁).1.bigSum fun k hk => (S.dependsOnRV_truncMod_comp hγ (hj k) (isUniform k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.bigSum_eq_bigSum_erase_eq_gt_add hγ hj' l).1, Function.update_self,
    bigSum_eq_bigSum4 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], condProj_eq_condProj toPair f3,
    condProj_paired_eq_condProj (Z := truncMod p (j l) ∘ linFormDefOneDef ι (ModP.absEqGt g l)) ind (fun _ _ e => congrArg (truncMod p (j l)) e) inPolar fix
      ((S.eqvIs3 hγ hl').eqv.dependsOnRV (isUniform l)),
    S.condProj_truncMod_comp_add hγ hl' (isUniform l), split]

private theorem inner__existsFin_le_inner_ (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : DependsOnRV (oneDefEqMap ι N) u) :
    inner_ (S.existsFinImpLeAdd γ ι N') u ≤ inner_ (S.existsFinImpLeAdd γ ι N) u := by
  refine aux239 h le (P := fun B => inner_ (S.existsFinImpLeAdd γ ι B) u ≤ inner_ (S.existsFinImpLeAdd γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.existsFin_eq_bigSum hγ hj, S.existsFin_eq_bigSum hγ hj', ← S.condProj_oneDef_bigSum_update hγ hj hl]
  exact (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and _).1 (zeroZero_abs_dependsOnRV_and _).2 _).2.2.1 u (hu.mono (factorsThru_oneDef hN))

private theorem inner__existsFin_eq_integralMul (h : N'.FG) (le : N ≤ N') :
    inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N') = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.inPolar_existsFin_and_dependsOnRV (ι := ι) hγ (aux372 h le)
  refine le_antisymm ?_ (S.integralMul_mul_logbRel_bot_le_inner__existsFin hγ h le)
  rw [inner__eq_inner_, ← norm, ← inner__eq_nrm_pow2]
  exact S.inner__existsFin_le_inner_ hγ h le fix

theorem condProj_oneDef_existsFin_eq (h : N'.FG) (le : N ≤ N') : condProj (oneDefEqMap ι N) (S.existsFinImpLeAdd γ ι N') = S.existsFinImpLeAdd γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.inPolar_existsFin_and_dependsOnRV (ι := ι) hγ (aux372 h le)
  obtain ⟨mem, self, -, -, imp2⟩ := proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and (oneDefEqMap ι N)).1 (zeroZero_abs_dependsOnRV_and _).2 (S.existsFinImpLeAdd γ ι N')
  have close := imp2 _ fix
  have up := S.inner__existsFin_le_inner_ hγ h le mem
  have dist_eq := dist_pow_eq_pow_add (S.existsFinImpLeAdd γ ι N) (condProj (oneDefEqMap ι N) (S.existsFinImpLeAdd γ ι N'))
  rw [inner__eq_inner_, S.inner__existsFin_eq_integralMul hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [condProj] at dist_eq ⊢
  linarith

private theorem inner__existsFin_le_integralMul (h : N.FG) (h' : N'.FG) :
    inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N') ≤ integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup (N ⊓ N') ⊥ := by
  have pr : condProj (oneDefEqMap ι N) (S.existsFinImpLeAdd γ ι N') = S.existsFinImpLeAdd γ ι (N ⊓ N') := by
    rw [field138 (locAnd_oneDef h h') (factorsThru_oneDef inf_le_left) (S.inPolar_existsFin_and_dependsOnRV hγ h').2.1, S.condProj_oneDef_existsFin_eq hγ h' inf_le_right]
  rw [← S.inner__existsFin_eq_integralMul (ι := ι) hγ h inf_le_left, ← pr, inner__eq_inner_]
  exact (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and _).1 (zeroZero_abs_dependsOnRV_and _).2 _).2.2.1 _ (S.inPolar_existsFin_and_dependsOnRV hγ h).2.1

private theorem inner__existsFin_eq_integralMul2 (h : N.FG) (h' : N'.FG) :
    inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N') = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup (N ⊓ N') ⊥ ∧
    S.existsFinImpLeAdd γ ι N ⊞₂ S.existsFinImpLeAdd γ ι N' = S.existsFinImpLeAdd γ ι (N ⊔ N') ⊞₂ S.existsFinImpLeAdd γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (integralMulRestrictIco p γ γ * ·) (logbRel_bot_add_logbRel h h')
  have left := nrm_pow_eq_nrm_pow_add_nrm (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N')
  have right := nrm_pow_eq_nrm_pow_add_nrm (S.existsFinImpLeAdd γ ι (N ⊔ N')) (S.existsFinImpLeAdd γ ι (N ⊓ N'))
  rw [(S.inPolar_existsFin_and_dependsOnRV hγ h).2.2, (S.inPolar_existsFin_and_dependsOnRV hγ h').2.2] at left
  rw [(S.inPolar_existsFin_and_dependsOnRV hγ hs).2.2, (S.inPolar_existsFin_and_dependsOnRV hγ (aux372 h inf_le_left)).2.2, inner__eq_inner_,
    S.inner__existsFin_eq_integralMul hγ hs inf_le_sup] at right
  have prod := inner__add_inner__inner_ (S.existsFinImpLeAdd γ ι (N ⊔ N') ⊞₂ S.existsFinImpLeAdd γ ι (N ⊓ N')) (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N')
  have h6 := inner__add_inner__inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι (N ⊔ N')) (S.existsFinImpLeAdd γ ι (N ⊓ N'))
  have h8 := inner__add_inner__inner_ (S.existsFinImpLeAdd γ ι N') (S.existsFinImpLeAdd γ ι (N ⊔ N')) (S.existsFinImpLeAdd γ ι (N ⊓ N'))
  rw [S.inner__existsFin_eq_integralMul hγ hs le_sup_left, inner__eq_inner_, S.inner__existsFin_eq_integralMul hγ h inf_le_left, inner__eq_inner_] at h6
  rw [S.inner__existsFin_eq_integralMul hγ hs le_sup_right, inner__eq_inner_, S.inner__existsFin_eq_integralMul hγ h' inf_le_right, inner__eq_inner_] at h8
  have le := S.inner__existsFin_le_integralMul (ι := ι) hγ h h'
  have dist_eq := dist_pow_eq_pow_add (S.existsFinImpLeAdd γ ι (N ⊔ N') ⊞₂ S.existsFinImpLeAdd γ ι (N ⊓ N')) (S.existsFinImpLeAdd γ ι N ⊞₂ S.existsFinImpLeAdd γ ι N')
  have nonneg := sq_nonneg (dist (S.existsFinImpLeAdd γ ι (N ⊔ N') ⊞₂ S.existsFinImpLeAdd γ ι (N ⊓ N')) (S.existsFinImpLeAdd γ ι N ⊞₂ S.existsFinImpLeAdd γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem inner__existsFin_eq_integralMul_mul_logbRel_bot (h : N.FG) (h' : N'.FG) : inner_ (S.existsFinImpLeAdd γ ι N) (S.existsFinImpLeAdd γ ι N') = integralMulRestrictIco p γ γ * logbRelIndexToAddSubgroup (N ⊓ N') ⊥ :=
  (S.inner__existsFin_eq_integralMul2 hγ h h').1
theorem existsFin_eq_existsFin (h : N.FG) (h' : N'.FG) :
    S.existsFinImpLeAdd γ ι N ⊞₂ S.existsFinImpLeAdd γ ι N' = S.existsFinImpLeAdd γ ι (N ⊔ N') ⊞₂ S.existsFinImpLeAdd γ ι (N ⊓ N') :=
  (S.inner__existsFin_eq_integralMul2 hγ h h').2

end ImpImp4
end CoreLib.JetTheory
