module

public import Arithmetic.CoreLib.Closed2VarPathImp
import Arithmetic.CoreLib.FintypeDecidableEqFintype.EqUZeroEq
import Arithmetic.CoreLib.LatticeSystem.FintypeDecidable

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

theorem nonempty_closedVar (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) (hf : FintypeDecidableEqFintype Q J f) : Nonempty (Closed2VarPathImp Q f) :=
  (hf.eqTrivObjZero hQ h).nonempty5.map FintypeDecidableEqFintype.eqU_zeroEq

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q f) (hQ : PlusImpIsTame Q)
theorem mem63 {x : VarPath N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed2.powerOf_zero_eq2 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem powerOf_sub_eq {x : VarPath N} (hx : Q x) (hf : Struct52 Q f) (ϑ : ℝ) :
    R.T.toSubUnitFintype.fn269 (R.T.powerOf (-ϑ) (R.U x)) = ϑ := by
  have := R.value (ImpImp4.fn264 (fun _ : Unit => x) fun _ => ϑ) (ImpImp4.andAnd (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [ImpImp4.fn264, LatticeSystem.Sub.one_matrix_unit_eq] using this
private theorem powerOf_sub_powerOf_sub_eq {x x' : VarPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toSubUnitFintype.fn269 (R.T.powerOf (-β) (R.U x) ⊔ R.T.powerOf (-β') (R.U x')) = f (ImpImp4.one_one2 x β x' β') := by
  rw [← R.value _ (ImpImp4.oneOne_andAnd hx hx' β β'), LatticeSystem.Sub.eq_false_along_eq]
  exact congrArg _ (congrArg₂ _ (LatticeSystem.Sub.along_unit_eq_gt_one_eq _).symm (LatticeSystem.Sub.along_unit_eq_gt_one_eq _).symm)
theorem rel_eq_eq {x x' : VarPath N} (hx : Q x) (hx' : Q x') (hf : Struct52 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.powerOf (-ϑ) (R.U x'))).toReal = f (ImpImp4.paired x x' ϑ) - ϑ := by
  have := R.powerOf_sub_powerOf_sub_eq hx hx' 0 ϑ
  rw [neg_zero, Closed2.powerOf_zero_eq2 (R.mem x hx)] at this
  rw [Closed2.rel_toReal_eq_rel (R.mem63 hx) (Closed2.powerOf_mem _ (R.mem63 hx')), this, R.powerOf_sub_eq hx' hf]
  rfl
private theorem rel_mem_unit_shift {x x' : VarPath N} (hx : Q x) (hx' : Q x') (hf : Struct52 Q f) (r : ℝ) :
    ModularVal.rel (⟨_, R.mem63 hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.mem63 hx'⟩) = f (ImpImp4.paired x x' r) - r := by
  have e : (ShiftLattice.shift r ⟨_, R.mem63 hx'⟩ : R.T.L Unit) = ⟨_, Closed2.powerOf_mem (-r) (R.mem63 hx')⟩ :=
    Subtype.ext ((R.T.fintypePowerOfOne (-r) ⟨_, R.mem63 hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := ModularVal.modular (⟨_, R.mem63 hx⟩ : R.T.L Unit) ⟨_, Closed2.powerOf_mem (-r) (R.mem63 hx')⟩
  rw [← R.rel_eq_eq hx hx' hf, Closed2.rel_toReal_eq_rel (R.mem63 hx) (Closed2.powerOf_mem _ (R.mem63 hx')), e, ModularVal.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrableOn_eq_gt_rel_unit_shift_ioi {x x' : VarPath N} (hx : Q x) (hx' : Q x') (hf : Struct52 Q f) {d : ℝ}
    (h : ∀ r, f (ImpImp4.paired x x' r) - r ≤ integralMaxMul d r) : IntegrableOn (fun r =>
      ModularVal.rel (⟨_, R.mem63 hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.mem63 hx'⟩)) (Set.Ioi 0) := by
  simp only [R.rel_mem_unit_shift hx hx' hf]
  refine integrableOn_ioi_zero2 (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.le_paired hx hx' r)) h
  simp only [← R.rel_eq_eq hx hx' hf]
  exact ENNReal.toReal_mono (Closed2.rel_ne3 (R.mem63 hx) (Closed2.powerOf_mem _ (R.mem63 hx')))
    (R.T.rel_le_rel3 _ (Closed2.powerOf_le_powerOf2 (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem one_eq_and_eq (hf : Struct52 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → VarPath.TameAndTame I x x' →
      f (ImpImp4.paired x x' ϑ) ≤ ϑ + integralMaxMul (VarPath.distOn I x x') ϑ) {x : VarPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toSubUnitFintype.fn269 (R.U x) = 0 := by
  have e : (ShiftLattice.base : R.T.L Unit) = ⟨_, R.mem63 hQ.zero⟩ :=
    Subtype.ext ((LatticeSystem.Sub.pow_unit_eq2 _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.mem63 hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := Closed2.powerOf_le_powerOf2 (neg_nonpos.2 hs) (R.mem x hx)
    rwa [Closed2.powerOf_zero_eq2 (R.mem x hx), R.T.fintypePowerOfOne (-s) ⟨_, R.mem63 hx⟩, neg_neg] at this
  · exact e ▸ R.integrableOn_eq_gt_rel_unit_shift_ioi hx hQ.zero hf fun r => (hQ.paired_le2 hp hx r).1
  · exact e ▸ R.integrableOn_eq_gt_rel_unit_shift_ioi hQ.zero hx hf fun r => (hQ.paired_le2 hp hx r).2
  · simpa only [neg_zero, Closed2.powerOf_zero_eq2 (R.mem x hx)] using R.powerOf_sub_eq hx hf 0
include hQ in
theorem eq_and_eq_zero (h : StructUnitFintype Q J Δ) (hf : FintypeDecidableEqFintype Q J f) {x : VarPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toSubUnitFintype.fn269 (R.U x) = 0 :=
  R.one_eq_and_eq hQ hf.field133 (hf.paired_le h) hx
include hQ in
private theorem window_eq_gt_powerOf {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toSubUnitFintype.fn269 (R.T.window φ (LatticeSystem.Sub.fn46 s.v fun i => R.T.powerOf (-s.β i) (R.U (s.x i)))) = f (s.window φ) := by
  rw [← R.value _ (ImpImp4.window_andAnd hQ.zero hx φ), Closed2.window, Closed2.powerOf_pow_eq_powerOf _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← LatticeSystem.Sub.eq_gt_one_eq_pow, ← LatticeSystem.Sub.fromCols_eq]
  congr 2
  funext i
  cases i <;> simp [ImpImp4.window, R.U_zero]
include hQ in
theorem eq_gt_powerOf_mul {arg48 : Type} (x x' : arg48 → VarPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = VarPath.trivObj ∧ x' a = VarPath.trivObj) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → arg48) (β : κ → ℝ),
      ExistsEqOne v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (fn94 : ExistsEq v) (a : κ → arg48) (β : κ → ℝ) :
    R.T.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => R.T.powerOf (c * β i) (R.U (x' (a i)))) =
      c * R.T.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => R.T.powerOf (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toSubUnitFintype.mem10 fn94 fun i => Closed2.powerOf_mem (β i) (R.mem63 (hx (a i)))
  have hL' := R.T.toSubUnitFintype.mem10 fn94 fun i => Closed2.powerOf_mem (c * β i) (R.mem63 (hx' (a i)))
  refine tendsto_nhds_unique ((Closed2.tendsto_eq_gt_window_atTop hL').comp (tendsto_id.const_mul_atTop hc))
    (((Closed2.tendsto_eq_gt_window_atTop hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.window_eq_gt_powerOf hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.window_eq_gt_powerOf hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (ImpImp4.window_andAnd (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, ImpImp4.window]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem app_eq7 (hf : Struct52 Q f) :
    ∃ a : R.T.SysAction (RenamingGroup N), ∀ (g : RenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.app_eq7 _ R.gen
    (fun (g : RenamingGroup N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α fn94 => by
      simpa only [one_mul] using R.eq_gt_powerOf_mul hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, VarPath.move_eq _⟩ 1
        (fun v a β fn94 => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, fn94⟩ g.2)
        one_pos v fn94 (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (Closed2.powerOf_zero_eq2 (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [VarPath.move_eq]
      exact (Closed2.powerOf_zero_eq2 (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), Closed2.powerOf_add_powerOf _ _ (R.mem _ p.1.2),
      fun g => Closed2.powerOf_add_powerOf _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [Closed2.powerOf_zero_eq2 (R.mem _ hx), Closed2.powerOf_zero_eq2 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : ImpImp4 N Unit Bool, s.AndAnd Q → (s.eqEqEq2 true q t).AndAnd Q → f (s.eqEqEq2 true q t) = f s)
include H
private theorem powerOf_sub_powerOf_sub {x x' : VarPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toSubUnitFintype.fn269 (R.T.powerOf (-β) (R.U x) ⊔ (R.T.powerOf (-(β' + t)) (R.U x')).smul q) =
      R.T.toSubUnitFintype.fn269 (R.T.powerOf (-β) (R.U x) ⊔ R.T.powerOf (-β') (R.U x')) := by
  have hs := ImpImp4.oneOne_andAnd hx hx' β β'
  have hs' : ((ImpImp4.one_one2 x β x' β').eqEqEq2 true q t).AndAnd Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.powerOf_sub_powerOf_sub_eq hx hx', ← H _ hs hs', ← R.value _ hs', LatticeSystem.Sub.eq_false_along_eq, LatticeSystem.Sub.smul_eq_smul7, ← LatticeSystem.Sub.along_unit_eq_gt]
  simp [ImpImp4.eqEqEq2, ImpImp4.one_one2, LatticeSystem.Sub.along_unit_eq_gt_one_eq]
include hQ
private theorem struct30 {x : VarPath N} (hx : Q x) : R.T.Struct55 q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.mem63 hx
  have hA := Closed2.smul_mem4 q (R.T.fintypeMemPowerOf (-t) _ hC)
  have h₁ : (R.T.powerOf (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.powerOf_sub_powerOf_sub H hx hx 0 0
    rw [neg_zero, zero_add, Closed2.powerOf_zero_eq2 hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (Closed2.eq324 hL
      (R.T.field73 _ _ (Closed2.powerOf_mem _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.powerOf (-t) (R.U x)).smul q := Closed2.le272 hC hA fun φ => by
    have e := R.powerOf_sub_powerOf_sub H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, Closed2.powerOf_zero_eq2 hC, R.U_zero, ← LatticeSystem.Sub.pow_unit_eq2 R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (Closed2.eq324 (Closed2.window_mem3 φ hA) (Closed2.window_mem3 φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [Closed2.powerOf_smul_eq_powerOf _ _ (R.T.fintypeMemPowerOf _ _ hC), ← Closed2.powerOf_add_powerOf _ _ hC, add_neg_cancel, Closed2.powerOf_zero_eq2 hC]
private theorem smul_eq_powerOf {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.powerOf t S :=
  ((R.U_zero ▸ R.struct30 hQ H hQ.zero : R.T.Struct55 q t R.T.o).struct32 R.gen
    (fun p => (R.struct30 hQ H p.1.2).powerOf p.2) hS).eq
end Scalar
end Closed2VarPathImp
theorem Closed2VarPathImp.fintypeDecidable49 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Closed2VarPathImp Q (Δ ℓ)) (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) :
    R.T.FintypeDecidableEqMem ℓ :=
  Closed2.fintypeDecidable8 (fun _ hS => R.smul_eq_powerOf hQ (fun s => h.struct4.prime ℓ hℓ s true) hS) hℓ
theorem Closed2VarPathImp.fn160 (R : Closed2VarPathImp Q J) (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) : R.T.FintypeDecidableEqMemNeZero := by
  intro ι _ _ S hS q hq
  rw [← LatticeSystem.Sub.smul_eq_smul7, R.smul_eq_powerOf hQ (fun s => h.unit s true q hq) hS, Closed2.powerOf_zero_eq2 hS]
set_option linter.unusedVariables false in
theorem FintypeDecidableEqFintype.le245 (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) (hf : FintypeDecidableEqFintype Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (x' : κ → VarPath N) (hs : s.AndAnd Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (ImpImp4.paired (s.x i) (x' i) 0) := by
  have := hf.field133.le_add_sum_oneOne (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.field133.oneOne_oneOne (hx' i) (hs.1 i), hf.field133.oneOne_eq_paired_sub (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (ImpImp4.oneOne_andAnd (hs.1 i) (hx' i) _ _)

end CoreLib
