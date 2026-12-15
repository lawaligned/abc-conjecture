module

public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
public import Arithmetic.CoreLib.NSAbsFinEq.SumMemNrmFrobLimit
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports
public import Arithmetic.CoreLib.NSAbsFinEq.PushforwardEqTow058570EqRes
import Arithmetic.CoreLib.NSAbsFinEq.NrmAddPowLe
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

def coordIdxDefEqGt (q l : ℕ) : Omega → ℕ := fun ω => ω (ModP.coordIdx q l)
def eqGtAddModDef {K : Type} [Field K] (W : FieldSystem K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![fn225 W l (coordIdxDefEqGt q l₁), fn225 W l fun ω => (coordIdxDefEqGt q l₁ ω + coordIdxDefEqGt q l₂ ω) % q, fn225 W l (coordIdxDefEqGt q l₂)]
def divMulPaired {K : Type} [Field K] (W : FieldSystem K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  fn225 W (3 / 2 * l) (ModP.paired (coordIdxDefEqGt q l₁) (coordIdxDefEqGt q l₂))

def coordIdxEqGt (q l₁ l₂ : ℕ) : Fin 3 → Omega → ℕ := ![coordIdxDefEqGt q l₁, fun ω => (coordIdxDefEqGt q l₁ ω + coordIdxDefEqGt q l₂ ω) % q, coordIdxDefEqGt q l₂]
def coordIdxSectionStruct (q l₁ l₂ : ℕ) : Finset CoordIdx := {ModP.coordIdx q l₁, ModP.coordIdx q l₂}
section Struct22
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem eqGt_eq_coordIdx {K : Type} [Field K] (W : FieldSystem K) (v : Fin 3) : eqGtAddModDef W l q l₁ l₂ v = fn225 W l (coordIdxEqGt q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem dependsOn_paired_coordIdx_set_coordIdx : DependsOn (ModP.paired (coordIdxDefEqGt q l₁) (coordIdxDefEqGt q l₂)) (coordIdxSectionStruct q l₁ l₂ : Set CoordIdx) := fun ω ω' h => by
  simp only [ModP.paired, coordIdxDefEqGt, h (ModP.coordIdx q l₁) (by simp [coordIdxSectionStruct]), h (ModP.coordIdx q l₂) (by simp [coordIdxSectionStruct])]
theorem dependsOn_coordIdx_set_coordIdx (v : Fin 3) : DependsOn (coordIdxEqGt q l₁ l₂ v) (coordIdxSectionStruct q l₁ l₂ : Set CoordIdx) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOn_paired_coordIdx_set_coordIdx h)
  fin_cases v <;> simp [coordIdxEqGt, h₁, h₂]

theorem pushforwardEq_eqGt_tow058570_eq {A : GlobalSystem} (P : Nat.Primes) (v : Fin 3) :
    A.pushforwardEqRes P (eqGtAddModDef A.toFieldSystem l q l₁ l₂ v) = eqGtAddModDef (A.res P) l q l₁ l₂ v := by
  rw [eqGt_eq_coordIdx, eqGt_eq_coordIdx, pushforwardEq_tow058570_eq_res P ⟨_, dependsOn_coordIdx_set_coordIdx v⟩]
theorem pushforwardEq_divMul_tow058570_eq {A : GlobalSystem} (P : Nat.Primes) :
    A.pushforwardEqRes P (divMulPaired A.toFieldSystem l q l₁ l₂) = divMulPaired (A.res P) l q l₁ l₂ :=
  pushforwardEq_tow058570_eq_res P ⟨_, dependsOn_paired_coordIdx_set_coordIdx⟩

private theorem coordIdx_eq_gt_coordOf (hq : 2 ≤ q) (a : ℕ) : coordIdxDefEqGt q a = fun ω => (ModP.coordOf q a ω).val := funext fun ω => by
  have lt : (ω (ModP.coordIdx q a) : ℕ) < q - 2 + 2 := (ω (ModP.coordIdx q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem isUniform_paired_coordOf [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : IsUniform (ModP.paired (ModP.coordOf q l₁) (ModP.coordOf q l₂)) :=
  NSEqFrobLimit.isUniform_eq_gt7 (ModP.isUniform_eq_gt_coordOf2 hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : FieldSystem K)
private theorem eq_gt_eq8 {Γ Δ : Type} (Z : Omega → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    fn225 W l (fun ω => f (Z ω)) = fn225 W l Z :=
  congrArg (l • ·) (ModP.ofRV_eq_ofRV3 (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem eqGt_eq_coordOf_add [NeZero q] (hq : 2 ≤ q) : eqGtAddModDef W l q l₁ l₂ =
    ![fn225 W l (ModP.coordOf q l₁), fn225 W l (ModP.coordOf q l₁ + ModP.coordOf q l₂), fn225 W l (ModP.coordOf q l₂)] := by
  simp only [eqGtAddModDef, coordIdx_eq_gt_coordOf hq, ← ZMod.val_add, eq_gt_eq8 W _ (ZMod.val_injective q)]
  rfl
private theorem divMul_eq_div_mul [NeZero q] (hq : 2 ≤ q) :
    divMulPaired W l q l₁ l₂ = fn225 W (3 / 2 * l) (ModP.paired (ModP.coordOf q l₁) (ModP.coordOf q l₂)) := by
  rw [divMulPaired, coordIdx_eq_gt_coordOf hq, coordIdx_eq_gt_coordOf hq]
  exact eq_gt_eq8 W (ModP.paired (ModP.coordOf q l₁) (ModP.coordOf q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end Struct22

theorem nrm_divMul_pow_eq {K : Type} [Field K] (W : FieldSystem K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    MetricCone.nrm (divMulPaired W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, MetricCone.nrm (eqGtAddModDef W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      MetricCone.inner_ (eqGtAddModDef W l q l₁ l₂ v) (divMulPaired W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have isUniform := isUniform_paired_coordOf hq h
  have nested : ∀ {Z : Omega → ZMod q}, IsUniform Z → ModP.FactorsThru Z (ModP.paired (ModP.coordOf q l₁) (ModP.coordOf q l₂)) →
      MetricCone.nrm (fn225 W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        MetricCone.inner_ (fn225 W l Z) (divMulPaired W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun eqGt5 fn => by
    rw [divMul_eq_div_mul W hq, MetricCone.inner__eq_inner_, inner__eq_mul2 W _ _ isUniform.1 fn, eqGt5.H, ZMod.card]
    exact ⟨NSEqFrobLimit.nrm_pow_eq_pow W l eqGt5, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [divMul_eq_div_mul W hq, nrm_pow_eq_pow_mul W _ isUniform.1, isUniform.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [eqGt_eq_coordOf_add W hq]
    fin_cases v
    · exact nested (ModP.isUniform_paired_iff_isUniform.1 isUniform).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (NSEqFrobLimit.isUniform_paired_eq_gt_add2 isUniform) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ModP.isUniform_paired_iff_isUniform.1 isUniform).2.1 fun _ _ e => congrArg Prod.snd e
theorem dist_eqGt_le_add {K : Type} [Field K] (W : FieldSystem K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (fn186 ρ (eqGtAddModDef W l q l₁ l₂ v)) (eqGtAddModDef W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (coordIdxEqGt q l₁ l₂ v) := ⟨_, dependsOn_coordIdx_set_coordIdx v⟩
  rw [← ((nrm_divMul_pow_eq W l hq h).2 v).1, eqGt_eq_coordIdx, nrm_pow_eq_pow_mul _ _ loc, dist_comm]
  exact dist_le_add_mul _ l loc hρ
theorem nrm_frobLimit_zeroOne_eqGt {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : FieldSystem K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    MetricCone.nrm (frobLimitImageExtend 2 (zeroOnePointOneOnePoint K) (eqGtAddModDef W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [eqGt_eq_coordOf_add W (by omega), NSEqFrobLimit.nrm_frobLimit_zeroOne_eq_nrm 2 W.mass]
  exact NSEqFrobLimit.nrm_add_pow_le W l (by omega) ho (isUniform_paired_coordOf (by omega) h)
theorem nrm_existsData_mass_zeroOne_eq_gt_eqGt {A : GlobalSystem} {d : DegreeFn A} {C} (hA : d.Struct65 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    MetricCone.nrm (existsData2Eq A.mass (zeroOnePointOneOnePoint ℚ) (fun v => fn186 ρ (eqGtAddModDef A.toFieldSystem l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := nrm_existsData_mass_zeroOne hA (y := fun v => fn186 ρ (eqGtAddModDef A.toFieldSystem l q l₁ l₂ v))
    (fun v => eqGt_eq_coordIdx A.toFieldSystem v ▸ rangeStep_tow058570 hA ⟨_, dependsOn_coordIdx_set_coordIdx v⟩) (fun v => integralIn6 ρ _) P
  simp only [pushforwardEq_eq_pushforwardEq, pushforwardEq_eqGt_tow058570_eq] at red
  have imp2 := (dist_frobLimit_le_sum (A.res P).mass P injective_zeroOne2 (fun v => fn186 ρ (eqGtAddModDef (A.res P) l q l₁ l₂ v))
    (eqGtAddModDef (A.res P) l q l₁ l₂) (0 : AlgebraicClosureZModOne P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => dist_eqGt_le_add (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at imp2
  have x2 := Real.le_sqrt_of_sq_le (nrm_frobLimit_zeroOne_eqGt (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : AlgebraicClosureZModOne P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add imp2 x2).trans_eq (add_comm _ _)))

end CoreLib.NSAbsFinEq
