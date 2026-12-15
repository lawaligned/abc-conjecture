module

public import Arithmetic.CoreLib.JetTheory.SingleOneTheoremImpEq
public import Arithmetic.CoreLib.JetTheory.AtTop
public import Arithmetic.CoreLib.ModP.DilatransvectionMonoEq

@[expose] public section

open Filter
noncomputable section
namespace CoreLib.JetTheory
open CoreLib.ModP
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : fn85 p m}

theorem eq_zero_of_mem_supportedAbs {c : ℤ} {v : VecPow p m} : v ∈ supportedAbsEq p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem mem_eqEq_iff_one {N : Struct50 p m} {v : VecPow p m} : v ∈ eqEq9 g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem eqEq_eq6 {N N' : Struct50 p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : eqEq9 g N = N' :=
  Submodule.ext fun v => by rw [mem_eqEq_iff_one, ← h, LinearEquiv.apply_symm_apply]

theorem eqEq_eq_one (g : fn85 p m) (v : VecPow p m) : eqEq9 g (fn287 v) = fn287 (g.1 v) := by
  rw [eqEq9, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem absEq_one_eq (l : ℕ) : ModP.absEqGt (1 : fn85 p m) l = basisVec l := rfl
theorem fn85.mul_one_eq_one3 (g g' : fn85 p m) (v : VecPow p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem EqEqSupportedAbsEq.mul {g' : fn85 p m} {k'' : ℕ →₀ ℤ} (h : EqEqSupportedAbsEq g k' k'') (h' : EqEqSupportedAbsEq g' k k') : EqEqSupportedAbsEq (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, eqEq9, eqEq9, eqEq9, ← Submodule.map_comp]; rfl
theorem pred46 {N : Struct50 p m} {c : ℤ} (h : N ≤ supportedAbsEq p m k c) : Pred35 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem invFun_one_basisVec_eq_basisVec_add_erase (a : ℕ) (u : VecPow p m) : (invFunEqSub a u).1 (basisVec a) = basisVec a + u.erase a := by
  rw [invFun_one_eq_add, Finsupp.single_eq_same, one_smul]
theorem invFun_one_eq2 {a : ℕ} (u : VecPow p m) {v : VecPow p m} (h : v a = 0) : (invFunEqSub a u).1 v = v := by
  rw [invFun_one_eq_add, h, zero_smul, add_zero]
theorem invFun_one_basisVec_eq_basisVec {a l : ℕ} (u : VecPow p m) (h : l ≠ a) : (invFunEqSub a u).1 (basisVec l) = basisVec l :=
  invFun_one_eq2 u (Finsupp.single_eq_of_ne h.symm)
theorem invFun_one_eq (a : ℕ) (u v : VecPow p m) : (invFunEqSub a u).1 v a = v a := by simp [invFun_one_eq_add]
theorem eqEq_invFun {a : ℕ} {u : VecPow p m} (h : u.erase a ∈ supportedAbsEq p m k (k a)) : EqEqSupportedAbsEq (invFunEqSub a u) k k := fun c =>
  eqEq_eq6 fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [invFun_one_eq_add, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [invFun_one_eq2 u ((invFun_one_eq a u v).symm.trans (eq_zero_of_mem_supportedAbs.1 H a ne))] at H
      · rwa [invFun_one_eq2 u (eq_zero_of_mem_supportedAbs.1 H a ne)]

def dilatransvectionMonoLapplyOne (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : fn85 p m :=
  NSExistsSetZero.dilatransvectionMonoEq (Finsupp.lapply b) ((u.1 - 1) • basisVec b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem dilatransvectionMono_one_eq_add_smul_one_sub (v : VecPow p m) : (dilatransvectionMonoLapplyOne b u).1 v = v + v b • (u.1 - 1) • basisVec b := NSExistsSetZero.dilatransvectionMono_one_eq_add _ _ v
theorem dilatransvectionMono_one_eq_mul (v : VecPow p m) : (dilatransvectionMonoLapplyOne b u).1 v b = u * v b := by
  simp [dilatransvectionMono_one_eq_add_smul_one_sub, sub_mul, mul_comm (v b)]
theorem dilatransvectionMono_one_eq (h : l ≠ b) (v : VecPow p m) : (dilatransvectionMonoLapplyOne b u).1 v l = v l := by
  simp [dilatransvectionMono_one_eq_add_smul_one_sub, Finsupp.single_eq_of_ne h]
theorem dilatransvectionMono_one_basisVec_eq_one_smul : (dilatransvectionMonoLapplyOne b u).1 (basisVec b) = u.1 • basisVec b := by
  rw [dilatransvectionMono_one_eq_add_smul_one_sub, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem dilatransvectionMono_one_basisVec_eq (h : l ≠ b) : (dilatransvectionMonoLapplyOne b u).1 (basisVec l) = basisVec l := by
  rw [dilatransvectionMono_one_eq_add_smul_one_sub, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem dilatransvectionMono_one_eq_zero (v : VecPow p m) (l : ℕ) : (dilatransvectionMonoLapplyOne b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [dilatransvectionMono_one_eq_mul, Units.mul_right_eq_zero]
  · rw [dilatransvectionMono_one_eq u h]
theorem eqEq_dilatransvectionMono (b : ℕ) (k : ℕ →₀ ℤ) : EqEqSupportedAbsEq (dilatransvectionMonoLapplyOne b u) k k := fun _ =>
  eqEq_eq6 fun v => by simp only [eq_zero_of_mem_supportedAbs, dilatransvectionMono_one_eq_zero]

def fn16 (p m a b : ℕ) : fn85 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem one_basisVec_eq_basisVec_swap (a b l : ℕ) : (fn16 p m a b).1 (basisVec l) = basisVec (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem absEq_zero_eq_basisVec (h : a ≠ b) : ∃ g : fn85 p m, ModP.absEqGt g 0 = basisVec a ∧ ModP.absEqGt g 1 = basisVec b := by
  refine ⟨fn16 p m 0 a * fn16 p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [ModP.absEqGt, fn85.mul_one_eq_one3, one_basisVec_eq_basisVec_swap, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, one_basisVec_eq_basisVec_swap,
      Equiv.swap_apply_left]
  · rw [ModP.absEqGt, fn85.mul_one_eq_one3, one_basisVec_eq_basisVec_swap, Equiv.swap_apply_left, one_basisVec_eq_basisVec_swap, Equiv.swap_apply_self]

end CoreLib.JetTheory
