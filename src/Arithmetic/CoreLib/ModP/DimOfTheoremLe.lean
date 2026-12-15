module

public import Arithmetic.CoreLib.ModP.SignEqTow067741One

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
open LatticeSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

private theorem dimOf_sup_le {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, FinSystem.dimOf (A j) ≤ c) : FinSystem.dimOf (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FinSystem.dimOf_bot_sub_eq]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [FinSystem.dimOf_le_dimOf_add_dimOf (A j) (s.sup A), h j]

namespace ImpIdem
variable (S : ImpIdem M) (N : ℕ)

def theorem3 : M.Sub Unit := ⨆ i, ((S.toImpIdemMulEqNe.iSupGeDef N).mapEnd (S.u 1)).mapEnd (S.π i)

theorem theorem_eq_iSup_mem_ici_iSup_mapEnd : S.theorem3 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, mapEndTopDef (S.U m * S.π l) := S.signEq_tow067741_one.iSup_mapEnd_one_mapEnd _

theorem theorem_eq_iSup_mem : S.theorem3 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, mapEndTopDef (S.V m * S.π l) := by
  rw [theorem3, S.join]
  exact S.signEq_tow067741_sub_one.iSup_mapEnd_one_mapEnd _

theorem pred_theorem [Infinite K] : S.Pred (S.theorem3 N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [theorem_eq_iSup_mem_ici_iSup_mapEnd]
    exact (S.signEq_tow067741_one.stab_iSup_mem_iSup _).1 i
  · rw [theorem_eq_iSup_mem_ici_iSup_mapEnd]
    exact (S.signEq_tow067741_one.stab_iSup_mem_iSup _).2 l
  · rw [theorem_eq_iSup_mem]
    exact (S.signEq_tow067741_sub_one.stab_iSup_mem_iSup _).2 l

theorem iSup_le_theorem : S.toImpIdemMulEqNe.iSupGeDef N ≤ S.theorem3 N := by
  rw [theorem_eq_iSup_mem_ici_iSup_mapEnd]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem ltLt_sub_le_theorem : S.toImpIdemMulEqNe.ltLt (-N) ≤ S.theorem3 N := by
  rw [theorem_eq_iSup_mem]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.zeroEqOne2, one_mul])

theorem dimOf_ltLt_sub_eq (i : ℤ) : FinSystem.dimOf (S.toImpIdemMulEqNe.ltLt (-i)) = FinSystem.dimOf (S.toImpIdemMulEqNe.iSupGeDef i) := by
  rw [← dimOf_eq_mapEnd_one (S.signEq_tow067741_sub_one.twistBy 1), ← dimOf_eq_mapEnd_one (S.signEq_tow067741_one.twistBy 1) (S.toImpIdemMulEqNe.iSupGeDef i)]
  exact congrArg FinSystem.dimOf (S.join i).symm

theorem dimOf_theorem_le_mul : FinSystem.dimOf (S.theorem3 N) ≤ (2 * N + 2) * FinSystem.dimOf (S.toImpIdemMulEqNe.iSupGeDef N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toImpIdemMulEqNe.iSupGeDef N).mapEnd (S.u 1)).mapEnd (S.π i)
  have le : S.theorem3 N ≤ S.toImpIdemMulEqNe.iSupGeDef N ⊔ S.toImpIdemMulEqNe.ltLt (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ mapEndTopDef (S.π i) := Sub.mapEnd_le_mapEnd _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toImpIdemMulEqNe.mapEnd_le3 (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toImpIdemMulEqNe.mapEnd_le3 (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := dimOf_sup_le (Finset.Ico (-N : ℤ) N) P fun i =>
    (FinSystem.dimOf_eq_mapEnd_le_dimOf _ _).trans (FinSystem.dimOf_eq_mapEnd_le_dimOf _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [FinSystem.dimOf_le_dimOf2 le, FinSystem.dimOf_le_dimOf_add_dimOf (S.toImpIdemMulEqNe.iSupGeDef N ⊔ S.toImpIdemMulEqNe.ltLt (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    FinSystem.dimOf_le_dimOf_add_dimOf (S.toImpIdemMulEqNe.iSupGeDef N) (S.toImpIdemMulEqNe.ltLt (-N)), S.dimOf_ltLt_sub_eq N]

theorem dimOf_theorem_le {ε : ℝ} (hε : 0 < ε) : ∃ N, FinSystem.dimOf (S.theorem3 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toImpIdemMulEqNe.tendsto_eq_gt_mul_dimOf_iSup_atTop.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := FinSystem.zero_le_dimOf (S.toImpIdemMulEqNe.iSupGeDef N)
  exact ⟨N, by nlinarith [S.dimOf_theorem_le_mul N]⟩
end ImpIdem
end CoreLib.ModP
