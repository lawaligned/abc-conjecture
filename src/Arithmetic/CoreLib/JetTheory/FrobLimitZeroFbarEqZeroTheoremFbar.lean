module

public import Arithmetic.CoreLib.JetTheory.SingleOneTheoremImpEq

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace CoreLib.JetTheory.NSEqEqDilatransvection
open MetricCone CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} (a b c : M.F)

theorem eqZero_zero_fbar_fbar_eq : eqZeroFbar a b c (0 : Fbar p) = a := ite_eq_left rfl
theorem eqZero_one_fbar_fbar_eq : eqZeroFbar a b c (1 : Fbar p) = b := by simp [eqZeroFbar]
theorem eqZero_eq : eqZeroFbar a b c ∞ = c := by simp [eqZeroFbar]
theorem mem_zeroFbar_iff_zero {P : OnePoint (Fbar p) → Prop} : (∀ v ∈ zeroFbarOnePoint p, P v) ↔ P (0 : Fbar p) ∧ P (1 : Fbar p) ∧ P ∞ := by
  simp only [zeroFbarOnePoint, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev frobLimitZeroFbarEqZeroTheoremFbar (s : OnePoint (Fbar p)) : M.F := frobLimit p (zeroFbarOnePoint p) (eqZeroFbar a b c) s

theorem frobLimit_one_sub_fbar (s : Fbar p) : frobLimitZeroFbarEqZeroTheoremFbar b a c (1 - s : Fbar p) = frobLimitZeroFbarEqZeroTheoremFbar a b c s := by
  classical
  let γ : GL (Fin 2) (Fbar p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : Fbar p, γ • (t : OnePoint (Fbar p)) = (1 - t : Fbar p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : Fbar p) : OnePoint (Fbar p)) = (1 : Fbar p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : Fbar p) : OnePoint (Fbar p)) = (0 : Fbar p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (Fbar p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (zeroFbarOnePoint p).image (γ • ·) = zeroFbarOnePoint p := by
    simp only [zeroFbarOnePoint, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [frobLimitZeroFbarEqZeroTheoremFbar, frobLimitZeroFbarEqZeroTheoremFbar, ← frobLimit_image_smul_eq p _ (eqZeroFbar a b c) s γ, nodes, fin]
  refine frobLimit_eq_frobLimit2 p _ _ _ _ (mem_zeroFbar_iff_zero.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, eqZero_zero_fbar_fbar_eq, eqZero_one_fbar_fbar_eq]
  · rw [inv_smul_eq_iff.2 e₀.symm, eqZero_zero_fbar_fbar_eq, eqZero_one_fbar_fbar_eq]
  · rw [inv_smul_eq_iff.2 e.symm, eqZero_eq, eqZero_eq]

section Sec134
variable {a b c} {N : Struct66 M} (ha : N.Pred64 a) (hb : N.Pred64 b) (hc : N.Pred64 c) (s : OnePoint (Fbar p))
include ha hb hc
private theorem pred_eqZero : ∀ v ∈ zeroFbarOnePoint p, N.Pred64 (eqZeroFbar a b c v) :=
  mem_zeroFbar_iff_zero.2 ⟨by rwa [eqZero_zero_fbar_fbar_eq], by rwa [eqZero_one_fbar_fbar_eq], by rwa [eqZero_eq]⟩
theorem pred_frobLimit : N.Pred64 (frobLimitZeroFbarEqZeroTheoremFbar a b c s) := pred_frobLimit2 p _ _ s N.opposite2 (pred_eqZero ha hb hc)
theorem frobLimit_eq_frobLimit : frobLimitZeroFbarEqZeroTheoremFbar a b (c ⊞₂ N.up) s = frobLimitZeroFbarEqZeroTheoremFbar a b c s ⊞₂ N.up := by
  classical
  have keep := frobLimit_eq_gt_smul p _ _ s N.opposite2 (pred_eqZero ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [zeroFbarOnePoint]), one_smul] at keep
  refine (frobLimit_eq_frobLimit2 p _ _ _ _ (mem_zeroFbar_iff_zero.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [eqZero_zero_fbar_fbar_eq, eqZero_zero_fbar_fbar_eq, ite_eq_right (OnePoint.coe_ne_infty _), MetricCone.zero_ge_zero_smul, zero_eq]
  · rw [eqZero_one_fbar_fbar_eq, eqZero_one_fbar_fbar_eq, ite_eq_right (OnePoint.coe_ne_infty _), MetricCone.zero_ge_zero_smul, zero_eq]
  · rw [eqZero_eq, eqZero_eq, ite_eq_left rfl, one_smul]
end Sec134

theorem smul_frobLimit_eq_frobLimit_smul {m : ℕ} {κ : ℝ} (X : ActSysActionStruct m M κ) (g : fn85 p m) (s : OnePoint (Fbar p)) :
    X.a g • frobLimitZeroFbarEqZeroTheoremFbar a b c s = frobLimitZeroFbarEqZeroTheoremFbar (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (frobLimit_eq_gt_eq2 p _ _ s (X.act.hom g) (X.act.dimOf g Unit)).symm.trans
    (frobLimit_eq_frobLimit2 p _ _ _ _ (mem_zeroFbar_iff_zero.2 ⟨?_, ?_, ?_⟩))
  · rw [eqZero_zero_fbar_fbar_eq, eqZero_zero_fbar_fbar_eq]; rfl
  · rw [eqZero_one_fbar_fbar_eq, eqZero_one_fbar_fbar_eq]; rfl
  · rw [eqZero_eq, eqZero_eq]; rfl

end CoreLib.JetTheory.NSEqEqDilatransvection
