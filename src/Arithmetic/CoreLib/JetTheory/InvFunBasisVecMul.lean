module

public import Arithmetic.CoreLib.JetTheory.DilatransvectionMonoLapplyOne

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.NSEqEqDilatransvection
open CoreLib.ModP
variable {p m a b : ℕ}

def fn267 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem eq_mem_finset_one (h : a ≠ b) (l : ℕ) : fn267 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [fn267, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem supportedAbs_one_eq_span (h : a ≠ b) : supportedAbsEq p m (fn267 a b) 1 = .span _ {basisVec a, basisVec b} := by
  have : {l | fn267 a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, eq_mem_finset_one h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [supportedAbsEq, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem sub_eq3 (v : VecPow p m) : fn287 (-v) = fn287 v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem smul_eq_smul4 {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : VecPow p m) : fn287 (n • u • v) = fn287 (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem field175 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (field27 i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem span_struct (v w : VecPow p m) : (Submodule.span _ {v, w} : Struct50 p m).FG := Submodule.fg_span (Set.toFinite _)
theorem field_le_span_basisVec (i : ℕ) (s : ZMod (p ^ (m + 1))) : field27 i a b s ≤ .span _ {basisVec a, basisVec b} := by
  have ha : basisVec a ∈ (.span _ {basisVec a, basisVec b} : Struct50 p m) := Submodule.subset_span (by simp)
  have hb : basisVec b ∈ (.span _ {basisVec a, basisVec b} : Struct50 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem spanAbs_eq_field_zero {g : fn85 p m} (h₀ : ModP.absEqGt g 0 = basisVec a) (h₁ : ModP.absEqGt g 1 = basisVec b) (s : ZMod (p ^ (m + 1))) :
    spanAbsEqZero g s = field27 0 a b s := by
  rw [spanAbsEqZero, field27, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem one_span_basisVec_eq [Fact p.Prime] : hyp 1 a ⊔ .span _ {basisVec a, basisVec b} = (⊤ : Struct50 p m) :=
  top_le_iff.1 ((isCompl_span_absEq (1 : fn85 p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [absEq_one_eq])) _))
theorem one_span_eq [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {basisVec a, basisVec b} = (fn287 (basisVec b) : Struct50 p m) := by
  have le : (fn287 (basisVec b) : Struct50 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_one_iff_eq_zero.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← absEq_one_eq a, (isCompl_span_absEq (1 : fn85 p m) a).inf_eq_bot, sup_bot_eq]

theorem eqEq_dilatransvectionMono_field_eq (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    eqEq9 (dilatransvectionMonoLapplyOne b u) (field27 i a b s) = field27 i a b (s * u.1) := by
  rw [field27, field27, eqEq9, Submodule.map_sup, ← eqEq9, ← eqEq9, eqEq_eq_one, eqEq_eq_one, map_nsmul, map_nsmul, map_add, map_smul, dilatransvectionMono_one_basisVec_eq_one_smul,
    dilatransvectionMono_one_basisVec_eq u h, smul_eq_smul4 u.isUnit, smul_smul]

def invFunBasisVecMul (p m a b : ℕ) : fn85 p m := invFunEqSub a (basisVec b) * dilatransvectionMonoLapplyOne b (-1)
theorem invFun_one_basisVec_eq_basisVec_add_basisVec (h : a ≠ b) : (invFunBasisVecMul p m a b).1 (basisVec a) = basisVec a + basisVec b := by
  rw [invFunBasisVecMul, fn85.mul_one_eq_one3, dilatransvectionMono_one_basisVec_eq _ h, invFun_one_basisVec_eq_basisVec_add_erase, Finsupp.erase_single_ne h]
theorem invFun_one_basisVec_eq_sub_basisVec (h : a ≠ b) : (invFunBasisVecMul p m a b).1 (basisVec b) = -basisVec b := by
  rw [invFunBasisVecMul, fn85.mul_one_eq_one3, dilatransvectionMono_one_basisVec_eq_one_smul, map_smul, invFun_one_basisVec_eq_basisVec _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem eqEq_invFun_field_zero (h : a ≠ b) : eqEq9 (invFunBasisVecMul p m a b) (field27 0 a b 1) = field27 0 a b 0 := by
  rw [field27, field27, eqEq9, Submodule.map_sup, ← eqEq9, ← eqEq9, eqEq_eq_one, eqEq_eq_one, map_nsmul, map_nsmul, map_add, map_smul, invFun_one_basisVec_eq_basisVec_add_basisVec h,
    invFun_one_basisVec_eq_sub_basisVec h, smul_neg (p ^ (0 + 1)), sub_eq3, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem eqEq_invFun3 (h : a ≠ b) : EqEqSupportedAbsEq (invFunBasisVecMul p m a b) (fn267 a b) (fn267 a b) := by
  refine (eqEq_invFun ?_).mul (eqEq_dilatransvectionMono _ b _)
  rw [Finsupp.erase_single_ne h, eq_mem_finset_one h a, ite_eq_left (by simp), supportedAbs_one_eq_span h]
  exact Submodule.subset_span (by simp)

end CoreLib.JetTheory.NSEqEqDilatransvection
