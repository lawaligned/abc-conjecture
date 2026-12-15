module

public import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
public import Arithmetic.CoreLib.JetTheory.AtTopOne
import Arithmetic.CoreLib.JetTheory.EqBoxEqGt

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAddMul
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime]

abbrev addMulBasisVecZero (p m : ℕ) : Struct50 p m := addMul (basisVec 0) m ⊔ addMul (basisVec 1) 1

theorem addMul3 : (addMulBasisVecZero p m).FG := (addMul4 _ _).sup (addMul4 _ _)

omit [Fact p.Prime] in
theorem addMul_le_span (a : VecPow p m) (i : ℕ) : addMul a i ≤ .span _ {a} :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem addMul_basisVec_vecPow_le {a b : ℕ} (h : a ≠ b) (i : ℕ) : addMul (basisVec a : VecPow p m) i ≤ hyp 1 b :=
  (addMul_le_span _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (NSAbsEqI.mem_one_iff_eq.2 (by simp [h])))

theorem disjoint_addMul_addMul (i i' : ℕ) : Disjoint (addMul (basisVec 0 : VecPow p m) i) (addMul (basisVec 1) i') :=
  (isCompl_span_absEq (1 : fn85 p m) 0).disjoint.mono (addMul_le_span _ i) (addMul_basisVec_vecPow_le one_ne_zero i')

theorem addMul_basisVec_zero_vecPow_add_one_addMul : addMul (basisVec 0 : VecPow p m) (m + 1) ⊔ addMul (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1) =
    addMulBasisVecZero p m ⊔ addMul (basisVec 0) (m + 1) := by
  rw [addMulBasisVecZero, sup_right_comm, sup_eq_right.2 (addMul_le_addMul _ m.le_succ), addMul_add_one_eq, addMul_add_one_eq, addMul, Nat.add_sub_cancel]
  have self := fun v : VecPow p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem addMul_basisVec_zero_vecPow : addMul (basisVec 0 : VecPow p m) (m + 1) ⊓ addMul (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1) =
    addMulBasisVecZero p m ⊓ addMul (basisVec 0) (m + 1) := by
  rw [addMulBasisVecZero, sup_inf_assoc_of_le _ (addMul_le_addMul _ m.le_succ), (disjoint_addMul_addMul (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (addMul_le_addMul _ m.le_succ) ?_)
  · rw [addMul_add_one_eq, addMul_add_one_eq]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := NSAbsEqI.mem_one_iff_eq.1 (addMul_basisVec_vecPow_le zero_ne_one (m + 1) (addMul_add_one_eq (basisVec 0 : VecPow p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (NSAddOrderOf.zMod_pow_add_one_pow_dvd_zMod le_rfl m c).1 (NSAddOrderOf.zMod_pow_add_one3.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [addMul_add_one_eq, addMul, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', NSAddOrderOf.pow_eq_zero le_rfl, _root_.zero_smul, add_zero]

variable {M : FinSystem.{0} (Fbar p)} {κ : ℝ} {ζ : Struct50 p m → M.F} (h : MassTotalOfEq m κ ζ)
include h

theorem addMul_basisVec_zero_addMul : ζ (addMul (basisVec 0) m) ⊞₂ ζ (addMul (basisVec 1) 1) = ζ (addMulBasisVecZero p m) :=
  h.eq224 (.inl (addMul4 _ _)) (.inl (addMul4 _ _)) (disjoint_addMul_addMul _ _)

theorem addMul_basisVec_zero_add : ζ (addMul (basisVec 0) (m + 1)) ⊞₂ ζ (addMul (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1)) =
    ζ (addMulBasisVecZero p m) ⊞₂ ζ (addMul (basisVec 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (addMul4 _ _)) (.inl (addMul4 _ _)), h.mod _ _ (.inl addMul3) (.inl (addMul4 _ _)), addMul_basisVec_zero_vecPow_add_one_addMul,
    addMul_basisVec_zero_vecPow]

theorem pred_addMul_basisVec_add {l : ℕ} (hl : l = 0 ∨ l = 1) :
    RFiltration.Pred64 (ζ (addMul (basisVec l) (m + 1))) (ζ (hyp 1 l)) (ζ (addMulBasisVecZero p m)) := by
  rw [addMul_add_one_eq]
  refine h.pred5 (Submodule.fg_span_singleton _) (atTop4 1 l) (isCompl_span_absEq 1 l) (.inl addMul3)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (addMul_le_span _ _)) (le_inf le_sup_right (addMul_basisVec_vecPow_le one_ne_zero _))
  · rw [sup_comm (addMulBasisVecZero p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (addMul_basisVec_vecPow_le zero_ne_one _)) (le_inf le_sup_right (addMul_le_span _ _))

end CoreLib.JetTheory.TransferProp.NSAddMul
