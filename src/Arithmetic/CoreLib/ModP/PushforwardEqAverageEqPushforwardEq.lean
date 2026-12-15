module

public import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.GlobalSystem.StepEqOneIffIntegralIn
import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Lift
open MetricCone

section Data
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def eqPtMatrixZeroDef (hc : Function.Injective fun i => ((zeroDefGe i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, ProjLine.IntegralIn (z v) ρ) : ProjLine.Data2 M 3 where
  g v := ProjLine.ptMatrix (((zeroDefGe v : ℤ) : K) : OnePoint K)
  det _ := ptMatrix_onePoint_det_ne _
  field16 := pairwise_eq_gt_ptMatrix hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((zeroDefGe i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, ProjLine.IntegralIn (z v) ρ}
theorem eqPt_eqAdd_eq_mul : (eqPtMatrixZeroDef hc z ρ h).eq_add = 3 * ρ := by simp [ProjLine.Data2.eq_add, eqPtMatrixZeroDef]
def oneZeroOneSubOne (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(zeroDefGe v : ℤ); 0, 1]
theorem eqPt_eq_castMat_oneZero (v : Fin 3) : (eqPtMatrixZeroDef hc z ρ h).g v = castMat K (oneZeroOneSubOne v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eqPtMatrixZeroDef, ptMatrix_onePoint_eq_one, oneZeroOneSubOne]
theorem supEq_oneZero_le (v : Fin 3) : supEqGtOneNatAbs (oneZeroOneSubOne v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [oneZeroOneSubOne, zeroDefGe]
theorem one_ne_zero4 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem eqPt_pred_one2 (h6 : ∀ v, ((6 - zeroDefGe v : ℤ) : K) ≠ 0) : (eqPtMatrixZeroDef hc z ρ h).Pred49 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨one_ne_zero4, fun v => by simpa [ProjLine.Data2.mulSum, eqPtMatrixZeroDef, ptMatrix_onePoint_eq_one, sub_eq_add_neg] using h6 v⟩
theorem stepSub {y : M.F} (h : ProjLine.IntegralIn y ρ) : StepSubEq y ρ := (stepEq_one_iff_integralIn.2 h).2

theorem nrm_eqPt_le_sum [Infinite K] (hM : M.totalOf = 1) {p : K × K} (hp : p ≠ 0) :
    nrm ((eqPtMatrixZeroDef hc z ρ h).eqGtTheoremPred.eq20 p) ≤ ∑ v, nrm (z v) := by
  let D₀ := eqPtMatrixZeroDef hc (fun _ => (0 : M.F)) 0 fun _ => ProjLine.IntegralIn.trivObj
  have zero : nrm (D₀.eqGtTheoremPred.eq20 p) ≤ 0 := by
    have := ((stepSub (D₀.integralIn13 hp)).nrm_le2 hM).1
    rwa [eqPt_eqAdd_eq_mul, mul_zero, Nat.cast_zero] at this
  have h4 := ProjLine.dist_le_sum_dist4 (eqPtMatrixZeroDef hc z ρ h) D₀ rfl p hp
  rwa [nrm_eq_zero_iff.1 (zero.antisymm (zero_le_nrm _))] at h4
end Data

theorem dist_average_eq_abs_average_abs {L : Type*} [ValLattice L] (hL : totalOf L = 1) (x : RFiltration L) : dist x.average2 x = |x.average| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), RFiltration.dist_pow_eq_dist_average_pow_add hL, RFiltration.average_eq_average2 hL, RFiltration.average_eq_zero5 hL, sq_abs]
  simp

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}

theorem pushforwardEq_average_eq_pushforwardEq (P) (y : A.M.F) : A.pushforwardEqRes P y.average2 = (A.pushforwardEqRes P y).average2 := by
  rw [RFiltration.average2, RFiltration.average2, GlobalSystem.pushforwardEq_aux_eq_pushforwardEq, GlobalSystem.pushforwardEq_average_eq_average]

theorem injective_eq_gt_zeroDef2 : Function.Injective fun i => ((zeroDefGe i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [zeroDefGe]
theorem sub_zeroDef_ne_zero (v : Fin 3) : ((6 - zeroDefGe v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [zeroDefGe]
theorem sub_zeroDef_algebraicClosure_ne (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - zeroDefGe v : ℤ) : AlgebraicClosureZModOne P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [zeroDefGe] <;> omega

def eqPtOneZeroEq (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, ProjLine.IntegralIn (z v) ρ) (fin : ∀ v, A.RangeStepFinite (z v)) : GlobalSystem.Data2FinImpMatrixFin A 3 :=
  ⟨eqPtMatrixZeroDef injective_eq_gt_zeroDef2 z ρ h, oneZeroOneSubOne, eqPt_eq_castMat_oneZero, fun v => by simp [oneZeroOneSubOne], fin, 3, supEq_oneZero_le⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ProjLine.IntegralIn (z v) ρ) (fin : ∀ v, A.RangeStepFinite (z v))
theorem eqPt_fin_eqAdd_eq : (eqPtOneZeroEq z ρ h fin).eq_add = 3 * ρ := eqPt_eqAdd_eq_mul (hc := injective_eq_gt_zeroDef2)
theorem eqPt_fin_pred_oneNamespace : (eqPtOneZeroEq z ρ h fin).Pred49 (oneNamespaceGlobalSystem (6, 1)) := eqPt_pred_one2 (hc := injective_eq_gt_zeroDef2) sub_zeroDef_ne_zero
theorem stepSub_eqPt_fin_oneNamespace : StepSubEq ((eqPtOneZeroEq z ρ h fin).eq20 (oneNamespaceGlobalSystem (6, 1))) (3 * ρ : ℕ) ∧
    ((eqPtOneZeroEq z ρ h fin).eq20 (oneNamespaceGlobalSystem (6, 1))).average = ∑ v, (z v).average ∧
    nrm ((eqPtOneZeroEq z ρ h fin).eq20 (oneNamespaceGlobalSystem (6, 1))) ≤ ∑ v, nrm (z v) := by
  have off := eqPt_fin_pred_oneNamespace h fin
  rw [← ProjLine.Data2.eq502 _ off, ← eqPt_fin_eqAdd_eq h fin]
  exact ⟨stepSub (ProjLine.Data2.integralIn13 _ off.1), ProjLine.Data2.average_eq_sum_average _ off.1,
    nrm_eqPt_le_sum (hc := injective_eq_gt_zeroDef2) A.mass off.1⟩
end Exact

theorem eqPt_oneNamespace_one_le (hA : Struct65 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ProjLine.IntegralIn (z v) ρ) (fin : ∀ v, A.RangeStepFinite (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((eqPtOneZeroEq z ρ h fin).eq20 (oneNamespaceGlobalSystem (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have h6 := hA.dataFin (eqPtOneZeroEq z ρ h fin) (6, 1) isCoprime_one_right (eqPt_fin_pred_oneNamespace h fin)
  have hC := hA.nonneg
  have h8 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [eqPt_fin_eqAdd_eq] at h6
  refine h6.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left h8 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem eqPt_eqCast_and_pred (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ProjLine.IntegralIn (z v) ρ)
    (fin : ∀ v, A.RangeStepFinite (z v)) : ∃ E' : ProjLine.Data2 (A.res P).M 3, (eqPtOneZeroEq z ρ h fin).EqCastMatAnd P E' ∧
      E'.Pred49 ((6 : ℤ), (1 : ℤ)) ∧ E'.eq20 ((6 : ℤ), (1 : ℤ)) =
        eqGt5 (K := AlgebraicClosure (ZMod P)) P (fun v => (zeroDefGe v : ℤ)) (fun v => A.pushforwardEqRes P (z v)) 6 := by
  let E' := eqPtMatrixZeroDef (injective_eq_gt_zeroDef_algebraicClosure_zMod hP) (fun v => A.pushforwardEqRes P (z v)) ρ fun v => GlobalSystem.integralIn_pushforwardEq P (h v)
  have off : E'.Pred49 ((6 : ℤ), (1 : ℤ)) := eqPt_pred_one2 (sub_zeroDef_algebraicClosure_ne P hP)
  refine ⟨E', ⟨eqPt_eq_castMat_oneZero, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.eq502 off, Int.cast_one]
  exact (eqGt_eq_one2 P (injective_eq_gt_zeroDef_algebraicClosure_zMod hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem le_one19 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ p : PrimeWindow C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [le269 7] with s tendstoAtTop p
  exact_mod_cast (tendstoAtTop.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem eq_abs2 (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ nrm w ≤ ∑ v, nrm (y v) + 6 ∧
      AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.pushforwardEqRes p.1 w) (eqGt5 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (zeroDefGe v : ℤ)) yb 6) ≤
          ∑ v, dist (A.pushforwardEqRes p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [dist_pushforwardEq_one_oneNamespace_of_abs hA h₀ (c + 2), le_one19 h₀, le_lam 18, le_lam (6 + 6 * C), le269 3, zero_lt_invPow_and_antitone_invPow_and]
    with s fib le2 hl x2 tendstoAtTop ⟨_, _, _, anti⟩ y R D hy hR hD
  have h6 : 0 ≤ R := (zero_le_nrm _).trans ((hy 0).range.nrm_le2 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h8 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one h6]
  choose z fin fn130 ht imp2 mean using fun v => (hy v).aux26 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, ProjLine.IntegralIn (z v) ρ := fun v => stepEq_one_iff_integralIn.1 (fn130 v)
  obtain ⟨range, h9, h10⟩ := stepSub_eqPt_fin_oneNamespace int fin
  have eq_add := eqPt_fin_eqAdd_eq int fin
  have h11 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have x3 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h14 := eqPt_oneNamespace_one_le hA int fin (one_le_pow₀ (by linarith)) h11
  set E := eqPtOneZeroEq z ρ int fin
  have h15 : |(E.eq20 (oneNamespaceGlobalSystem (6, 1))).average| ≤ 6 := by
    rw [h9]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.average2 hA (GlobalSystem.rangeStep2 E.toData2 fin (oneNamespaceGlobalSystem (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h14.trans (add_le_add x3 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (RFiltration.nrm_average_le (L := A.M.Sub Unit) A.mass _).trans (h10.trans ?_)
    have : ∀ v, nrm (z v) ≤ nrm (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, imp2 v, show nrm (z v) = dist (z v) 0 from rfl,
        show nrm (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have h16 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.eq_add) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [eq_add, show E.H = 3 from rfl]
      push_cast at h11 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := x3.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) tendstoAtTop 3])
    refine (fib E (by rw [eq_add]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, x4, e⟩ := eqPt_eqCast_and_pred p.1 (le2 p) int fin
    have h₁ : dist (A.pushforwardEqRes p.1 (E.eq20 (oneNamespaceGlobalSystem (6, 1))).average2) (A.pushforwardEqRes p.1 (E.eq20 (oneNamespaceGlobalSystem (6, 1)))) ≤ 6 :=
      (pushforwardEq _ _ _).trans ((dist_average_eq_abs_average_abs (L := A.M.Sub Unit) A.mass _).trans_le h15)
    have h₂ := (hp E' red (6, 1) x4).trans (anti (Nat.zero_le _))
    have h₃ := dist_eqGt_le_sum_dist p.1 (injective_eq_gt_zeroDef_algebraicClosure_zMod (le2 p)) (fun v => A.pushforwardEqRes p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.pushforwardEqRes p.1 (z v)) (yb v) ≤ 2 + dist (A.pushforwardEqRes p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.pushforwardEqRes p.1 (y v)) _).trans (by linarith [pushforwardEq p.1 (z v) (y v), imp2 v])
    rw [e, Sc.lamInvPow, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end CoreLib.ModP.Lift
