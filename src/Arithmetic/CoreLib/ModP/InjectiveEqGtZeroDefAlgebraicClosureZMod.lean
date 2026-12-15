module

public import Arithmetic.CoreLib.ModP.UpperEndToNNRealDefToNNGe
import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

section Sec110
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def fn6 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def fn127 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem eqGt_eq_frobLimit_onePoint (z : Fin k → M.F) (s : ℤ) :
    eqGt5 p c z s = frobLimit p (fn6 K c) (fn127 c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem mem_iff_exists_onePoint {v : OnePoint K} : v ∈ fn6 K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [fn6]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem onePoint_eq (z : Fin k → M.F) (i : Fin k) : fn127 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [fn127, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem sum_eq_sum3 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ fn6 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem eqGt_eq_frobLimit_onePoint2 {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : eqGt5 p c z s = frobLimit p (fn6 K c) w ((s : K) : OnePoint K) := by
  refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_
  obtain ⟨i, rfl⟩ := mem_iff_exists_onePoint.1 fn94
  exact (onePoint_eq hc z i).trans (h i).symm

theorem dist_eqGt_le_sum_dist (z z' : Fin k → M.F) (s : ℤ) : dist (eqGt5 p c z s) (eqGt5 p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (dist_frobLimit_le_sum_mem_dist p (fn6 K c) (fn127 c z) (fn127 c z') _).trans_eq ?_
  simp only [sum_eq_sum3 hc, onePoint_eq hc]
theorem nrm_eqGt_le_sum (z : Fin k → M.F) (s : ℤ) : nrm (eqGt5 p c z s) ≤ ∑ v, nrm (z v) := by
  refine (nrm_frobLimit_le_sum_mem_nrm p (fn6 K c) (fn127 c z) _).trans_eq ?_
  simp only [sum_eq_sum3 hc, onePoint_eq hc]
theorem eqGt_eq_gt_eq3 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ S : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit S) = FinSystem.dimOf S) (z : Fin k → M.F) (s : ℤ) :
    eqGt5 p c (fun v => FinSystem.fn101 φ hφ (z v)) s = FinSystem.fn101 φ hφ (eqGt5 p c z s) := by
  rw [eqGt_eq_frobLimit_onePoint2 p hc (w := fun v => FinSystem.fn101 φ hφ (fn127 c z v)) fun i => by rw [onePoint_eq hc]]
  exact frobLimit_eq_gt_eq2 p _ _ _ φ hφ
theorem eqGt_eq_one2 (hM : M.totalOf = 1) (D : ProjLine.Data2 M k) (hg : ∀ v, D.g v = ProjLine.ptMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    eqGt5 p c D.z s = (D.h hM).eq20 ((s : K), 1) :=
  frobLimit_eq_pointOf p (fn6 K c) (fn127 c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_iff_exists_onePoint)
    (fun v => by simp [ProjLine.Data2.mulSum, hg, ProjLine.ptMatrix, ProjLine.pointOf]) fun v => (onePoint_eq hc _ v).symm
theorem eqGt_eq_gt_smul_eq_eqGt_ge {a a' : M.F} (h : RFiltration.Opposite a a') {y : Fin k → M.F} (hy : ∀ v, RFiltration.Pred64 a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : eqGt5 p c (fun v => y v ⊞₂ α • a) s = eqGt5 p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [eqGt_eq_frobLimit_onePoint2 p hc (w := fun v => fn127 c y v ⊞₂ α • a) fun i => by rw [onePoint_eq hc],
    frobLimit_eq_gt_smul p _ _ _ h (fun v fn94 => ?_) fun _ => α, sum_eq_sum3 hc, eqGt_eq_frobLimit_onePoint]
  · simp
  · obtain ⟨i, rfl⟩ := mem_iff_exists_onePoint.1 fn94
    rw [onePoint_eq hc]
    exact hy i
end Sec110

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ Δ : Type}
theorem smul_eqGt_eq_eqGt {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : Ren) (z : Fin k → W.M.F) (s : ℤ) : g • eqGt5 p c z s = eqGt5 p c (fun v => g • z v) s :=
  (eqGt_eq_gt_eq3 p hc (W.act.hom g) (W.fintypeSubDimOf g Unit) z s).symm
theorem dependsOnRV_eqGt {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : Omega → Γ} {z : Fin k → W.M.F} (hz : ∀ v, DependsOnRV Z (z v)) (s : ℤ) : DependsOnRV Z (eqGt5 p c z s) := fun g hg => by
  rw [smul_eqGt_eq_eqGt hc]
  exact congrArg (eqGt5 p c · s) (funext fun v => hz v g hg)
theorem injective_eq_gt_zeroDef_algebraicClosure_zMod (hp : 7 ≤ p) : Function.Injective fun i => ((zeroDefGe i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, zeroDefGe i ∈ Set.Iio p := fun i => by
    have : zeroDefGe i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective zeroDefGe := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem eqGt_eq_gt_smul_ofRV_eq_ge [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, DependsOnRV Z (y v)) (α : ℝ≥0) (s : ℤ) :
    eqGt5 p c (fun v => α • ofRV W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • ofRV W E ⊞₂ eqGt5 p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.aux426 hi
  simp only [← hB.top, eq70 (_ • B.top W)]
  exact eqGt_eq_gt_smul_eq_eqGt_ge p hc B.opposite2 (fun v => Struct4.pred58 ((hy v).offPart hZ')) α s

end CoreLib.ModP
