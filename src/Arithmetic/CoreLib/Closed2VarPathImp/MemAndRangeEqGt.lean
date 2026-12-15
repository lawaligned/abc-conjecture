module

public import Arithmetic.CoreLib.Closed2VarPathImp.NonemptyClosedVar
import Arithmetic.CoreLib.IntegrableEqGtGaussianReal
import Arithmetic.CoreLib.Closed.TendstoEqGt
import Arithmetic.CoreLib.Closed2VarPathImp.PowerOfEqIntegralMaxNorm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : VarPath N → Prop} {J f : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N}

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q f)
variable (hQ : PlusImpIsTame Q) (hf : Struct52 Q f) (hp : FinsetVarPathImpTameAndImp Q f) {x : VarPath N}

include hQ in
private theorem mem_unit : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem powerOf_mem_unit (hx : Q x) (β t : ℝ) : R.powerOfExpMul x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.mem_unit hQ) (R.T.fintypeMemPowerOf _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitone_powerOf (hx : Q x) (β : ℝ) : Antitone (R.powerOfExpMul x β) := fun t _ h =>
  le_inf inf_le_left (R.powerOf_mul_rescaleBy_le hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem memAnd_range_powerOf (hx : Q x) (β : ℝ) : R.T.MemAndMemLeAnd (Set.range (R.powerOfExpMul x β)) (R.fn201 x β) :=
  (Closed2.memAnd_range_existsMem_range (R.powerOf_mem_unit hQ hx β) (R.antitone_powerOf hQ hf hp hx β)).1
private theorem mem_unit2 (hx : Q x) (β : ℝ) : R.fn201 x β ∈ R.T.C Unit := (R.memAnd_range_powerOf hQ hf hp hx β).1
private theorem le_powerOf (hx : Q x) (β t : ℝ) : R.fn201 x β ≤ R.powerOfExpMul x β t := (R.memAnd_range_powerOf hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem atTop_powerOf_eq_gt_window (hx : Q x) (β φ : ℝ) :
    R.T.toLatticeSystemRelFintypeSubImp.Eq7 atTop (R.powerOfExpMul x β) fun _ => R.T.window φ (R.fn201 x β) :=
  (Closed2.memAnd_range_existsMem_range (R.powerOf_mem_unit hQ hx β) (R.antitone_powerOf hQ hf hp hx β)).2 φ
private theorem eq_mul_gaussianReal_norm (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.fn87 (R.fn201 x β) φ = φ * gaussianRealZeroOneRealAbs x.norm β := by
  refine tendsto_nhds_unique
    (Closed2.tendsto_eq_gt8 (R.mem_unit2 hQ hf hp hx β) (R.le_powerOf hQ hf hp hx β) (R.atTop_powerOf_eq_gt_window hQ hf hp hx β φ))
    (((tendsto_eq_gt_integralMax x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [powerOfExpMul, R.powerOf_eq_integralMax_norm hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).rescaleBy_norm_eq_mul (Real.exp_pos t),
    Function.comp_apply]
theorem memAnd4 (hx : Q x) (β : ℝ) :
    R.T.MemAndLe (R.fn201 x β) ∧ R.T.fn262 (R.fn201 x β) = gaussianRealZeroOneRealAbs x.norm β := by
  have rk : R.T.fn262 (R.fn201 x β) = gaussianRealZeroOneRealAbs x.norm β := (R.eq_mul_gaussianReal_norm hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.fn201 x β ≤ R.T.o.pow Unit := (R.le_powerOf hQ hf hp hx β 0).trans (inf_le_left.trans (LatticeSystem.Sub.pow_unit_eq2 _).ge)
  exact ⟨(Closed2.eq_mul_of_memAnd_iff (R.mem_unit2 hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.eq_mul_gaussianReal_norm hQ hf hp hx β hφ, rk⟩
theorem antitone6 (hx : Q x) : Antitone (R.fn201 x) := fun β β' h => by
  refine (R.memAnd_range_powerOf hQ hf hp hx β).2.2 _ (R.mem_unit2 hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.le_powerOf hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed2.powerOf_le_powerOf2
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem rescaleBy_mul_eq2 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.fn201 (x.rescaleBy ξ) (ξ * β) = R.fn201 x β := by
  have e : R.powerOfExpMul (x.rescaleBy ξ) (ξ * β) = R.powerOfExpMul x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [powerOfExpMul, Function.comp_apply, Real.exp_add, Real.exp_log hξ, VarPath.rescaleBy_eq_rescaleBy_mul, mul_assoc]
  rw [fn201, fn201, e, (add_right_surjective _).range_comp]
theorem trivObj_eq_le_zero (β : ℝ) : R.fn201 VarPath.trivObj β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.memAnd4 hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).norm_eq_zero_iff_eq_trivObj.2 rfl, gaussianReal_zero_eq_le] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.eq135 Closed2.memAnd_pow_pow.1 pure.2.1 ?_).trans (LatticeSystem.Sub.pow_unit_eq2 _)
    rw [Closed2.memAnd_pow_pow.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (Closed2.memAnd_bot_sub_bot_sub.1.eq135 pure bot_le (rk.trans Closed2.memAnd_bot_sub_bot_sub.2.symm).le).symm
theorem memAnd_range_eq_gt (hx : Q x) : R.T.MemAndMem2 (Set.range fun β => R.T.powerOf (-β) (R.fn201 x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.memAnd4 hQ hf hp hx β).2
  obtain ⟨n, hn, sup, fn269⟩ := Closed2.memAnd_range_eq_gt_powerOf_sub_and (fun β => (R.memAnd4 hQ hf hp hx β).1)
    (R.antitone6 hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_eq_gt_gaussianReal _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_gaussianReal_sub_lt] at fn269
  obtain ⟨-, -, h6⟩ := R.one_eq_and_eq hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.fn201 x β ≤ R.T.powerOf β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, VarPath.rescaleBy_one_eq] using (R.le_powerOf hQ hf hp hx β 0).trans inf_le_right
    have := (Closed2.powerOf_le_powerOf_iff (-β) (R.mem_unit2 hQ hf hp hx β) (R.T.fintypeMemPowerOf _ _ hC)).2 h
    rwa [← Closed2.powerOf_add_powerOf _ _ hC, neg_add_cancel, Closed2.powerOf_zero_eq2 hC] at this
  exact Closed2.eq324 hn (R.mem63 hx) le (h6.trans fn269.symm).le ▸ sup
theorem app_eq_move_one (a : R.T.SysAction (RenamingGroup N)) (ha : ∀ (g : RenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : RenamingGroup N) (hx : Q x) (β : ℝ) : a.app g (R.fn201 x β) = R.fn201 (x.move g.1) β := by
  have e : ∀ t, a.app g (R.powerOfExpMul x β t) = R.powerOfExpMul (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [LatticeSystem.Sub.pow_unit_eq2] at ho
    rw [powerOfExpMul, a.aux41 g (R.mem_unit hQ) (R.T.fintypeMemPowerOf _ _ (R.mem _ hs)), ho, a.powerOf g _ _ (R.mem _ hs), ha g _ hs,
      VarPath.rescaleBy_move_eq_move, powerOfExpMul]
  have := a.memAnd_app g (Set.forall_mem_range.2 (R.powerOf_mem_unit hQ hx β)) (R.memAnd_range_powerOf hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.powerOfExpMul x β = _ from funext e] at this
  exact this.eq301 (R.memAnd_range_powerOf hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_eq_gt_eq_gt_powerOf_atTop {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → VarPath N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.fn87 (LatticeSystem.Sub.fn46 v fun i => R.powerOfExpMul (y i) (b i) t) φ) atTop
      (𝓝 (R.T.fn87 (LatticeSystem.Sub.fn46 v fun i => R.fn201 (y i) (b i)) φ)) :=
  Closed2.tendsto_eq_gt8 (Closed2.mem60 v fun i => R.mem_unit2 hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => LatticeSystem.Sub.along_along _ (R.le_powerOf hQ hf hp (hy i) _ t))
    (Closed2.eq_gt_eq_gt_eq_gt_window v fun i => R.atTop_powerOf_eq_gt_window hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem eq_gt_mul_eq_mul_eq_gt {arg48 : Type} (x x' : arg48 → VarPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = VarPath.trivObj ∧ x' a = VarPath.trivObj) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → arg48) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → ExistsEqOne v → f ⟨v, fun i => (x' (a i)).rescaleBy (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).rescaleBy (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → arg48) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.fn87 (LatticeSystem.Sub.fn46 v fun i => R.fn201 (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.fn87 (LatticeSystem.Sub.fn46 v fun i => R.fn201 (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_eq_gt_eq_gt_powerOf_atTop hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_eq_gt_eq_gt_powerOf_atTop hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : arg48 → VarPath N) (p : arg48 × Set.Ioi (0 : ℝ)) : VarPath N := (x p.1).rescaleBy p.2
  let U (p : (arg48 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.powerOf p.2 (R.U (y x p.1))
  let U' (p : (arg48 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.powerOf (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : arg48 × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = VarPath.trivObj ∧ y x' p₀ = VarPath.trivObj := by simp only [y, p₀, VarPath.rescaleBy_one_eq, h₀, h₀', and_self]
  have ho := R.mem_unit hQ
  obtain ⟨B, hB⟩ := AbsGenUnit.aux416.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := AbsGenUnit.eval_eq_gt_eval.{0} v (fun i => (AbsGenUnit.gen (p₀, 0)).fn60 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (AbsGenUnit.eq_eq8 R.T.toSubUnitFintype R.T.toSubUnitFintype U U' (fun p => Closed2.powerOf_mem _ (R.mem63 (hy _)))
    (fun p => Closed2.powerOf_mem _ (R.mem63 (hy' _))) ⟨c, hc.le⟩
    (fun v α fn94 => R.eq_gt_powerOf_mul hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β fn94 => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) fn94) hc v fn94
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, AbsGenUnit.eval, LatticeSystemRelFintypeSubImp.rel_eq_rel8, U, U', z.1, z.2, R.U_zero, mul_zero, Closed2.powerOf_zero_eq2 ho,
    LatticeSystem.Sub.pullback_one_matrix_eq, ← Closed2.powerOf_pow_eq_powerOf _ ho, mul_left_comm c] at key
  simp only [Closed2.fn87, powerOfExpMul]
  rw [key, ENNReal.toReal_mul]
  rfl
end Closed2VarPathImp

end CoreLib
