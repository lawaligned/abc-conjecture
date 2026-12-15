module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure
import Arithmetic.CoreLib.NSAbsFinEq.SumMemNrmFrobLimit
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.NSAbsFinEq.MaxAbsSubZero
import Arithmetic.CoreLib.ModP.DependsOnRVOfRV
import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
import Arithmetic.CoreLib.RFiltration.IntegralUnivIci

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {k : ℕ} (hM : M.totalOf = 1)
set_option linter.unusedSectionVars false

private theorem ptMatrix_ptMatrix {a b : OnePoint K} (h : a ≠ b) :
    ProjLine.ptMatrix a 0 0 * ProjLine.ptMatrix b 0 1 ≠ ProjLine.ptMatrix a 0 1 * ProjLine.ptMatrix b 0 0 := by
  cases a <;> cases b <;> simp_all [ProjLine.ptMatrix, eq_comm]
private def eq42 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, ProjLine.IntegralIn (z v) (ρ v)) : ProjLine.Data2 M k where
  g v := ProjLine.ptMatrix (N v)
  det v := by rw [ProjLine.ptMatrix_det_eq_one]; exact one_ne_zero
  field16 _ _ h := ptMatrix_ptMatrix (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem injective10 (D : ProjLine.Data2 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • ProjLine.ptMatrix (N v) 0) : Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.field16 hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem existsData_eq2 (D : ProjLine.Data2 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • ProjLine.ptMatrix (N v) 0)
    {s : K × K} (hs : s ≠ 0) : existsData2Eq hM N D.z s = (D.h hM).eq20 s := by
  have ex : ∃ D' : ProjLine.Data2 M k, (∀ v, D'.g v = ProjLine.ptMatrix (N v)) ∧ D'.z = D.z :=
    ⟨eq42 (injective10 D hg) D.int, fun _ => rfl, rfl⟩
  have statement_eq := ProjLine.smul_eq_aux_sum ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, RFiltration.aux_zero_eq2]) (by simp) s 1 one_ne_zero
  rw [existsData2Eq, dite_eq_left ex]
  simpa [RFiltration.aux_zero_eq2] using statement_eq.symm
theorem eq_eq {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, ProjLine.IntegralIn (z v) (ρ v)) : ∃ D : ProjLine.Data2 M k, (∀ v, D.g v = ProjLine.ptMatrix (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨eq42 hN hz, fun _ => rfl, rfl, rfl⟩
private theorem existsData_eq3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, ProjLine.IntegralIn (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : existsData2Eq hM N z s = (eq42 hN hz).eqGtTheoremPred.eq20 s :=
  existsData_eq2 hM (eq42 hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
private theorem eq_zero86 (D : ProjLine.Data2 M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.eqGtTheoremPred.eq20 s = 0 := by
  let D₀ : ProjLine.Data2 M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := ProjLine.smul_eq_aux_sum D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [ProjLine.eq_zero111 D₀ s hs, RFiltration.aux_zero_eq2] using drop
theorem dist_existsData_le_sum {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, ProjLine.IntegralIn (z v) ρ) (hz' : ∀ v, ∃ ρ, ProjLine.IntegralIn (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (existsData2Eq hM N z s) (existsData2Eq hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ MetricCone.nrm (existsData2Eq hM N z s) ≤ ∑ v, MetricCone.nrm (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [existsData_eq3 hM hN hz hs, existsData_eq3 hM hN hz' hs]
  refine ⟨ProjLine.dist_le_sum_dist4 (eq42 hN hz) (eq42 hN hz') rfl s hs, ?_⟩
  have := ProjLine.dist_le_sum_dist4 (eq42 hN hz) (eq42 hN fun _ => ProjLine.IntegralIn.trivObj) rfl s hs
  rwa [eq_zero86 (eq42 hN fun _ => ProjLine.IntegralIn.trivObj) (fun _ => rfl) hs] at this
theorem nrm_existsData_eq_nrm {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, ProjLine.IntegralIn (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    MetricCone.nrm (existsData2Eq hM N z s) = MetricCone.nrm (existsData2Eq hM N z s') := by
  choose ρ hz using hz
  rw [existsData_eq3 hM hN hz hs, existsData_eq3 hM hN hz hs', ← sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _),
    RFiltration.nrm_pow_eq_integral, RFiltration.nrm_pow_eq_integral, ProjLine.Struct21.lawOn_eq_lawOn4 _ hs hs']
theorem injective_zeroOne2 : Function.Injective (zeroOnePointOneOnePoint K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [zeroOnePointOneOnePoint]
theorem integralIn6 (ρ : ℕ) (x : M.F) : ProjLine.IntegralIn (fn186 ρ x) ρ := by
  refine .aux406 (fun a => ?_) (RFiltration.aux323 _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [fn186, RFiltration.aux_step_eq_le, NNReal.coe_natCast, low, high, RFiltration.aux_step_eq_step_add_mul_sub, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem image_eq_zero_one (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_eq_sum3 {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem frobLimit_eq_existsData_pointOf {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, ProjLine.IntegralIn (z v) ρ) (s : OnePoint K) : frobLimitImageExtend p N z s = existsData2Eq hM N z (ProjLine.pointOf s) := by
  choose ρ hz using hz
  rw [existsData_eq3 hM hN hz (ProjLine.ne_zero34 s)]
  refine ModP.frobLimit_eq_pointOf p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change ProjLine.ptMatrix (N v) 0 0 * (ProjLine.pointOf (N v)).1 + ProjLine.ptMatrix (N v) 0 1 * (ProjLine.pointOf (N v)).2 = 0
  cases N v <;> simp [ProjLine.ptMatrix, ProjLine.pointOf]
theorem dist_frobLimit_le_sum {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (frobLimitImageExtend p N z s) (frobLimitImageExtend p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ MetricCone.nrm (frobLimitImageExtend p N z s) ≤ ∑ v, MetricCone.nrm (z v) :=
  ⟨(ModP.dist_frobLimit_le_sum_mem_dist p _ _ _ s).trans_eq (by simp only [sum_eq_sum3 hN, hN.extend_apply]),
    (ModP.nrm_frobLimit_le_sum_mem_nrm p _ _ s).trans_eq (by simp only [sum_eq_sum3 hN, hN.extend_apply])⟩
set_option linter.unusedVariables false in
theorem nrm_frobLimit_eq_nrm2 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    MetricCone.nrm (frobLimitImageExtend p N z s) = MetricCone.nrm (frobLimitImageExtend p N z s') := ModP.nrm_frobLimit_eq_nrm_frobLimit p _ _ s s'
theorem aux460 (x y z : M.F) : let h := frobLimitImageExtend p (zeroOnePointOneOnePoint K) ![x, y, z] (0 : K)
    MetricCone.nrm h ^ 2 ≤ MetricCone.inner_ x h + MetricCone.inner_ (y ⊞₂ z) h := by
  have inj := injective_zeroOne2 (K := K)
  have main := le_add20 p hM (zeroOnePointOneOnePoint K 0) (zeroOnePointOneOnePoint K 1) (zeroOnePointOneOnePoint K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (zeroOnePointOneOnePoint K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [frobLimitImageExtend, image_eq_zero_one]
  exact main
omit hM in
theorem smul_frobLimit_eq_frobLimit_eq_gt_smul (W : FieldSystem K) (g : RenamingGroup) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • frobLimitImageExtend p N z s = frobLimitImageExtend p N (fun v => g • z v) s := by
  classical
  refine (ModP.frobLimit_eq_gt_eq2 p _ _ s (W.act.hom g) (W.fintypeSubDimOf g Unit)).symm.trans (ModP.frobLimit_eq_frobLimit2 p _ _ _ s fun v fn94 => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 fn94
  rw [hN.extend_apply, hN.extend_apply]
  rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : FieldSystem K) {Γ Δ : Type}
theorem nrm_pow_eq_pow_mul (l : ℝ≥0) {Z : Omega → Γ} (h : Loc Z) : MetricCone.nrm (fn225 W l Z) ^ 2 = l ^ 2 * ModP.H Z := by
  rw [← ModP.nrm_ofRV_pow_eq (W := W) h, ← mul_pow, ← nrm_smul_eq_mul_nrm]
  rfl
theorem inner__eq_mul2 (l l' : ℝ≥0) {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : ModP.FactorsThru Z' Z) :
    MetricCone.inner_ (fn225 W l Z) (fn225 W l' Z') = l * l' * ModP.H Z' := by
  rw [← ModP.inner__ofRV_eq (W := W) h h', ← inner__smul_eq_inner_]
  rfl
theorem dist_le_sqrt_add_dist (l : ℝ≥0) {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') : dist (fn225 W l Z) (fn225 W l Z') ≤
    l * (√(ModP.H (ModP.paired Z Z') - ModP.H Z') + √(ModP.H (ModP.paired Z Z') - ModP.H Z)) :=
  (MetricCone.dist_smul_eq_mul_dist l _ _).trans_le (mul_le_mul_of_nonneg_left (ModP.dist_ofRV_le_sqrt h h') l.coe_nonneg)
theorem smul_eq_smul21 (g : RenamingGroup) (l : ℝ≥0) {Z : Omega → Γ} (h : Loc Z) : g • fn225 W l Z = fn225 W l (permute g Z) :=
  (W.eqEq_smul_eq_smul g l _).trans (congrArg (l • ·) (ModP.smul_ofRV_eq_ofRV g h))
private theorem lawOn_eq_gaussianReal_zero2 (l : ℝ≥0) {Z : Omega → Γ} (h : Loc Z) :
    (fn225 W l Z).lawOn = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(ModP.H Z) * z := by
  have law : (W.F (VarPath.F (Setoid.ker Z))).lawOn = _ := ModP.ofRV_lawOn_eq_gaussianReal h
  rw [fn225, RFiltration.smul_lawOn_eq_map, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (ModP.zero_le24 Z), ModP.zero_le24 Z]
theorem dist_le_add_mul (l : ℝ≥0) {Z : Omega → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (fn225 W l Z) (fn186 ρ (fn225 W l Z)) ≤ 2 + 2 * (l ^ 2 * ModP.H Z) / ρ := by
  have tail := NSAddPowLe2.dist_aux_le_mul_dist2 (lawOn_eq_gaussianReal_zero2 W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos (fn225 W l Z)
  have clip := (RFiltration.lipschitzWith_one_aux (ρ : ℝ≥0)).dist_le_mul (fn225 W l Z) ((fn225 W l Z).aux26 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (ModP.zero_le24 Z), NNReal.coe_natCast] at tail
  rw [show CoreLib.totalOf (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((fn225 W l Z).aux11 ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))

end CoreLib.NSAbsFinEq
