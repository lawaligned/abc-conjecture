module

public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.ModP.DependsOnRVOfRV

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

theorem existsData_eq {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (hM : M.totalOf = 1) {k : ℕ} (D : ProjLine.Data2 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = ProjLine.ptMatrix (N v)) {s : K × K} (hs : s ≠ 0) :
    existsData2Eq hM N D.z s = (D.h hM).eq20 s :=
  existsData_eq2 hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def oneZeroOneSubOne : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem ptMatrix_zeroOne_eq_castMat (K : Type) [Field K] (v : Fin 3) : ProjLine.ptMatrix (zeroOnePointOneOnePoint K v) = castMat K (oneZeroOneSubOne v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [zeroOnePointOneOnePoint, ProjLine.ptMatrix, oneZeroOneSubOne, castMat]
theorem oneZero_det_eq_one (v : Fin 3) : (oneZeroOneSubOne v).det = 1 := by
  fin_cases v <;> simp [oneZeroOneSubOne]
theorem supEq_oneZero_le (v : Fin 3) : supEqGtOneNatAbs (oneZeroOneSubOne v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [oneZeroOneSubOne]
theorem zero_one_ne_zero2 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : GlobalSystem} {Γ : Type} {Z : Omega → Γ} {I : Finset CoordIdx} {l : ℝ≥0} {ρ : ℕ}
theorem pushforwardEq_tow058570_eq_res (P : Nat.Primes) (h : Loc Z) : A.pushforwardEqRes P (fn225 A.toFieldSystem l Z) = fn225 (A.res P) l Z := by
  rw [fn225, GlobalSystem.pushforwardEq_smul_eq_smul, GlobalSystem.pushforwardEq_eq_res2 P (ModP.ker_isTame h), fn225]
theorem pushforwardEq_eq_pushforwardEq (P : Nat.Primes) (y : A.M.F) : A.pushforwardEqRes P (fn186 ρ y) = fn186 ρ (A.pushforwardEqRes P y) := by
  rw [fn186, fn186, GlobalSystem.pushforwardEq_aux_eq_pushforwardEq2, GlobalSystem.pushforwardEq_aux_eq_pushforwardEq_aux]

theorem rangeStep_tow058570_and_tow058570 {d : DegreeFn A} {C : ℝ} (hA : d.Struct65 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set CoordIdx)) :
    A.RangeStepFinite (fn186 ρ (fn225 A.toFieldSystem l Z)) ∧
    d.D (fn186 ρ (fn225 A.toFieldSystem l Z)) ≤ C * (MetricCone.nrm (fn225 A.toFieldSystem l Z) + 1) ∧
    ∀ a, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I) Unit ((fn186 ρ (fn225 A.toFieldSystem l Z)).step a) := by
  have on := VarPath.tame4 (ModP.dependsOn_set_coordIdx_iff.1 h)
  have field137 := on.rescaleBy (ξ := l) (by positivity)
  rw [fn225, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.field39 _ 1 0 one_pos ρ ⟨I, field137⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [fn186, RFiltration.aux_step_eq_le]
  split_ifs
  exacts [LatticeSystem.Struct70.top _, .gen ⟨_, _, ⟨I, field137⟩, field137, rfl⟩, .bot _]

theorem rangeStep_tow058570 {d : DegreeFn A} {C : ℝ} (hA : d.Struct65 C) (h : Loc Z) : A.RangeStepFinite (fn186 ρ (fn225 A.toFieldSystem l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [fn225, MetricCone.zero_ge_zero_smul]
    exact (GlobalSystem.RangeStepFinite.trivObj.aux26 0 one_pos).aux11 ρ
  · exact (rangeStep_tow058570_and_tow058570 hA hl h.choose_spec).1

theorem nrm_existsData_mass_zeroOne {d : DegreeFn A} {C : ℝ} (hA : d.Struct65 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.RangeStepFinite (y v))
    (hρ : ∀ v, ProjLine.IntegralIn (y v) ρ) (P : Nat.Primes) : MetricCone.nrm (existsData2Eq A.mass (zeroOnePointOneOnePoint ℚ) y (0, 1)) ≤
      MetricCone.nrm (frobLimitImageExtend (K := AlgebraicClosure (ZMod P)) P (zeroOnePointOneOnePoint _) (fun v => A.pushforwardEqRes P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := eq_eq (M := A.M) injective_zeroOne2 (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := eq_eq (M := (A.res P).M) injective_zeroOne2 (ρ := fun _ => ρ)
    fun v => GlobalSystem.integralIn_pushforwardEq P (hρ v)
  let E : GlobalSystem.Data2FinImpMatrixFin A 3 := ⟨D, oneZeroOneSubOne, fun v => (hg v).trans (ptMatrix_zeroOne_eq_castMat ℚ v), oneZero_det_eq_one, hf, 1, supEq_oneZero_le⟩
  obtain ⟨fn198, h0, -, hP⟩ := hA.goodReduction E
  have field32 := (hP P D' ⟨fun v => (hg' v).trans (ptMatrix_zeroOne_eq_castMat _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (zero_one_ne_zero2 ℚ) (zero_one_ne_zero2 _)
  rw [← existsData_eq _ D' hg' (zero_one_ne_zero2 _), ← existsData_eq _ D hg (zero_one_ne_zero2 ℚ), hz'] at field32
  rw [frobLimit_eq_existsData_pointOf (A.res P).mass P injective_zeroOne2 fun v => ⟨ρ, GlobalSystem.integralIn_pushforwardEq P (hρ v)⟩]
  exact le_of_sq_le_sq (field32.ge.trans' (by linarith [h0 P])) (zero_le_nrm _)

end CoreLib.NSAbsFinEq
