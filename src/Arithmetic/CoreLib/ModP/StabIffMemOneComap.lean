module

public import Arithmetic.CoreLib.ModP.Mk0PowPowNeZero
public import Arithmetic.CoreLib.ModP.ExistsMemEqEqActOnBinaryMonomials
public import Arithmetic.CoreLib.ModP.TheoremCarrierEqEqEqDefMul
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSAlg
open ProjLine MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K} {m : ℕ}

theorem stab_iff_mem_oneComap {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ oneComapEqGt T, f.1 x ∈ oneComapEqGt T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem mem_mapEnd_oneComap_iff_exists_mem_oneComap {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {T : M.Sub Unit} {y : M.W} :
    y ∈ oneComapEqGt (T.mapEnd f) ↔ ∃ x ∈ oneComapEqGt T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : ImpIdemMulEqNe M}
theorem eq_zero60 (hG : G.Pred23 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem aux_eq_sum_mem (hG : G.Pred23 m) (f : ℤ → K) : G.aux43 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.eq309 fun j => ?_
  rw [G.aux_mul_eq_smul, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.neImpImp i j hi, _root_.smul_zero]
  · intro hj
    rw [eq_zero60 hG hj, mul_zero]
theorem sum_mem_eq_one2 (hG : G.Pred23 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' => f.1 x) ((aux_eq_sum_mem hG 1).symm.trans G.aux_one_eq_one2)
  simpa [LinearMap.sum_apply] using h
theorem one_mem_oneComap_iSup (i : ℤ) (x : M.W) : (G.π i).1 x ∈ oneComapEqGt (G.iSupGeDef i) :=
  oneComap_le_oneComap (le_iSup₂ (f := fun l (_ : l ≥ i) => mapEndTopDef (G.π l)) i le_rfl) (mem_mapEnd_oneComap_iff_exists_mem_oneComap.2 ⟨x, trivial, rfl⟩)
theorem one_eq_zero6 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ oneComapEqGt (G.iSupGeDef j)) : (G.π i).1 x = 0 := by
  have : (G.iSupGeDef j).mapEnd (G.π i) ≤ ⊥ := by
    rw [G.iSup_mapEnd_eq_iSup_ge_mapEnd_mul]
    refine iSup₂_le fun l hl => le229 fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := mem_mapEnd_oneComap_iff_exists_mem_oneComap.1 hy
    rw [G.neImpImp i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from oneComap_le_oneComap this (mem_mapEnd_oneComap_iff_exists_mem_oneComap.2 ⟨x, hx, rfl⟩)) ()
theorem mul_ge_zero_smul {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.eqEq14).step a = G.iSupGeDef ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [RFiltration.smul_step_step (by positivity)]
  push_cast
  rfl
theorem one_mem_oneComap_mul (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ oneComapEqGt ((((2 * n : ℕ) : ℝ≥0) • G.eqEq14).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [RFiltration.zero_rFiltration_step_zero, mem_oneComap_iff_eq_gt_mem]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [mul_ge_zero_smul hn, this, Int.ceil_intCast]
    exact one_mem_oneComap_iSup i x
theorem le_mul_add_one {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ oneComapEqGt ((((2 * n : ℕ) : ℝ≥0) • G.eqEq14).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, MetricCone.zero_ge_zero_smul] at ha hx
    rw [RFiltration.zero_rFiltration_step_zero, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [mul_ge_zero_smul hn] at hx
    refine hi (one_eq_zero6 (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : ImpIdem M} (hS : S.toImpIdemMulEqNe.Pred23 m)
include hS
theorem eq_mul6 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toImpIdemMulEqNe.eq309 fun j => S.toImpIdemMulEqNe.eq220 fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.mulEqMul, mul_assoc, S.neImpImp _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.ltImpMulEqZero α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.mulAddEq, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.mulEqMul, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem one_eq10 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toImpIdemMulEqNe.eq309 fun j => S.toImpIdemMulEqNe.eq220 fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.addMulEqMul, ← mul_assoc, S.neImpImp _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.ltImpMul β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.addMulEq, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.addMulEqMul,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : SpecialLinearGroupFinImp M)
def eqOneEqOneEq (hS : S.toImpIdemMulEqNe.Pred23 m) : ImpEndImp K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'.val.toRingHom.toMonoidHom).comp S.ρ
  oneZeroOneEq2 α := (congrArg Subtype.val ((S.oneZeroOneEq2 α).trans (eq_mul6 hS α))).trans (by simp)
  oneZeroOneEq β := (congrArg Subtype.val ((S.oneZeroOneEq β).trans (one_eq10 hS β))).trans (by simp)
  invZeroOneEq t := (congrArg Subtype.val ((S.invZeroOneEq t).trans (aux_eq_sum_mem hS _))).trans (by simp)

theorem eq103 [Infinite K] (hS : S.toImpIdemMulEqNe.Pred23 m) : ∃ R : Struct41 K M.W m, R.toImpEndImp = eqOneEqOneEq S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (eqOneEqOneEq S hS).of_exists7
  exact ⟨⟨eqOneEqOneEq S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.neImpImp i j h),
    fun i hi => congrArg Subtype.val (eq_zero60 hS hi), fun i l => congrArg Subtype.val (S.addMulEqMul i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem pred_oneComap_oneComap (hS : S.toImpIdemMulEqNe.Pred23 m) {T : M.Sub Unit} (hT : S.Pred T) : (eqOneEqOneEq S hS).Pred (oneComapEqGt T) :=
  fun l => ⟨stab_iff_mem_oneComap.1 (hT.2 l).1, stab_iff_mem_oneComap.1 (hT.2 l).2⟩

theorem one_mem_oneComap_mul_ge_zero_smul (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.Pred (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ oneComapEqGt (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      oneComapEqGt ((((2 * n : ℕ) : ℝ≥0) • theoremCarrierTheoremCarrierEq (S.ρ g) S.toImpIdemMulEqNe.eqEq14 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine oneComap_le_oneComap (RFiltration.step_le_step_add _ _ _ _) ⟨?_, stab_iff_mem_oneComap.1 (S.stab_one hy g) _ (stab_iff_mem_oneComap.1 (hy.1 i) x hx)⟩
  rw [← theoremCarrier_smul_eq_smul, theoremCarrier_step_eq_step]
  exact mem_mapEnd_oneComap_iff_exists_mem_oneComap.2 ⟨_, one_mem_oneComap_mul n i x, rfl⟩

theorem theoremCarrier_average_eq_average (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (x : M.F) : (theoremCarrierTheoremCarrierEq u x).average = x.average := by
  rw [theoremCarrierTheoremCarrierEq, FinSystem.fn101, RFiltration.pushforward_average_eq_average]
theorem defMul_average_eq_zero (s : OnePoint K) : (S.defMulAddField s).average = 0 := by
  have h : S.toImpIdemMulEqNe.eqEq14.average + S.toImpIdemMulEqNe.w'.average = 0 := by rw [← RFiltration.average_eq_average_add_average, S.toImpIdemMulEqNe.opposite_eqEq, RFiltration.zero_average_eq_zero]
  rw [← S.defMul_infty_eq, SpecialLinearGroupFinImp.defMulAddField, theoremCarrier_average_eq_average] at h
  rw [SpecialLinearGroupFinImp.defMulAddField, theoremCarrier_average_eq_average]
  linarith

end CoreLib.ModP.NSAlg
