module

public import Arithmetic.CoreLib.ProjLine.ConstEqEqEqInner
public import Arithmetic.CoreLib.LatticeSystem.MemOneComapIffExists

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def eqGt4 (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem antitone_eqGt (z : M.F) : Antitone (eqGt4 z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem step_eq_eqGt (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = eqGt4 z m := by rw [h, eqGt4]

theorem eqGt_eq_top {z : M.F} {R : ℕ} (h : IntegralIn z R) {m : ℤ} (hm : m ≤ -R) : eqGt4 z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem eqGt_eq_bot2 {z : M.F} {R : ℕ} (h : IntegralIn z R) {m : ℤ} (hm : (R : ℤ) < m) : eqGt4 z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : OppositePair M)

def swap : OppositePair M := ⟨c.z', c.z, c.R, (eq70 _ _).trans c.opposite2, c.integralIn2⟩

def defPrOfLinearMap (m : ℤ) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := c.mul_eq_and_eq.choose m

def prOf (m : ℤ) : M.W →ₗ[K] M.W := (defPrOfLinearMap c m).1

theorem one_eq_one8 (m : ℤ) (w : M.W) : (defPrOfLinearMap c m).1 w = prOf c m w := rfl

theorem prOf_eq_prOf (m : ℤ) (w : M.W) : prOf c m (prOf c m w) = prOf c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.mul_eq_and_eq.choose_spec.1 m)) w

theorem prOf_eq_zero2 {l m : ℤ} (h : l ≠ m) (w : M.W) : prOf c l (prOf c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.mul_eq_and_eq.choose_spec.2.1 l m h)) w

theorem sum_mem_prOf_eq_eq (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, prOf c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.mul_eq_and_eq.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem prOf_mem_step_sub (m : ℤ) (w : M.W) : prOf c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).oneComapEqGt := by
  rw [← c.mul_eq_and_eq.choose_spec.2.2.2.1 m]
  exact mem_mapEnd_oneComap_iff_exists_mem_oneComap.2 ⟨w, mem_top_sub_unit_oneComap w, rfl⟩

theorem prOf_mem_eqGt_oneComap (m : ℤ) (w : M.W) : prOf c m w ∈ (eqGt4 c.z m).oneComapEqGt := (prOf_mem_step_sub c m w).1

theorem prOf_mem_eqGt_sub (m : ℤ) (w : M.W) : prOf c m w ∈ (eqGt4 c.z' (-m)).oneComapEqGt := by
  rw [← step_eq_eqGt _ (Int.cast_neg m).symm]
  exact (prOf_mem_step_sub c m w).2

private theorem mapEnd_top_sub_unit_le_oneComap_defPr {l m : ℤ} (h : l ≠ m) :
    Sub.mapEnd (c.mul_eq_and_eq.choose m) (⊤ : M.Sub Unit) ≤ Sub.oneComapCompLeft (defPrOfLinearMap c l) ⊥ := le229 fun _ hw => by
  obtain ⟨v, -, rfl⟩ := mem_mapEnd_oneComap_iff_exists_mem_oneComap.1 hw
  exact mem_oneComap_iff_one.2 (mem_bot_sub_unit_oneComap_iff_eq.2 (prOf_eq_zero2 c h v))

variable {c} {m : ℤ} {w : M.W}

theorem mem_eqGt_oneComap_iff : w ∈ (eqGt4 c.z m).oneComapEqGt ↔ ∀ l < m, prOf c l w = 0 := by
  constructor
  · intro hw l hl
    have : eqGt4 c.z m ≤ Sub.oneComapCompLeft (defPrOfLinearMap c l) ⊥ :=
      (c.mul_eq_and_eq.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => mapEnd_top_sub_unit_le_oneComap_defPr c (hl.trans_le hi).ne)
    exact mem_bot_sub_unit_oneComap_iff_eq.1 (mem_oneComap_iff_one.1 (oneComap_le_oneComap this hw))
  · intro h
    rw [← sum_mem_prOf_eq_eq c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact oneComap_le_oneComap (antitone_eqGt _ hl) (prOf_mem_eqGt_oneComap c l w)

theorem mem_eqGt_sub_oneComap : w ∈ (eqGt4 c.z' (-m)).oneComapEqGt ↔ ∀ l > m, prOf c l w = 0 := by
  constructor
  · intro hw l hl
    have : eqGt4 c.z' (-m) ≤ Sub.oneComapCompLeft (defPrOfLinearMap c l) ⊥ :=
      (step_eq_eqGt _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.mul_eq_and_eq.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => mapEnd_top_sub_unit_le_oneComap_defPr c (hi.trans_lt hl).ne')
    exact mem_bot_sub_unit_oneComap_iff_eq.1 (mem_oneComap_iff_one.1 (oneComap_le_oneComap this hw))
  · intro h
    rw [← sum_mem_prOf_eq_eq c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact oneComap_le_oneComap (antitone_eqGt _ (neg_le_neg hl)) (prOf_mem_eqGt_sub c l w)

theorem eq255 {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → prOf c l w = prOf c l w') : w = w' := by
  rw [← sum_mem_prOf_eq_eq c w, ← sum_mem_prOf_eq_eq c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem prOf_eq_zero5 (h : (c.R : ℤ) < m) (w : M.W) : prOf c m w = 0 := by
  simpa only [eqGt_eq_bot2 c.int h, mem_bot_sub_unit_oneComap_iff_eq] using prOf_mem_eqGt_oneComap c m w

theorem prOf_eq_zero6 (h : m < -(c.R : ℤ)) (w : M.W) : prOf c m w = 0 := by
  simpa only [eqGt_eq_bot2 c.integralIn2 (lt_neg_of_lt_neg h), mem_bot_sub_unit_oneComap_iff_eq] using prOf_mem_eqGt_sub c m w

theorem eq_zero90 (h : w ∈ (eqGt4 c.z (m + 1)).oneComapEqGt) (h' : w ∈ (eqGt4 c.z' (-m)).oneComapEqGt) : w = 0 :=
  eq255 fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (mem_eqGt_sub_oneComap.1 h' l) fun hl => mem_eqGt_oneComap_iff.1 h l (by omega)

theorem sub_prOf_mem_eqGt_add_one_oneComap (h : w ∈ (eqGt4 c.z m).oneComapEqGt) : w - prOf c m w ∈ (eqGt4 c.z (m + 1)).oneComapEqGt :=
  mem_eqGt_oneComap_iff.2 fun l hl => by
    rcases eq_or_ne l m with rfl | h6
    · rw [map_sub, prOf_eq_prOf, sub_self]
    · rw [map_sub, prOf_eq_zero2 c h6, mem_eqGt_oneComap_iff.1 h l (by omega), sub_self]

theorem sub_prOf_mem_eqGt (h : w ∈ (eqGt4 c.z' (-m)).oneComapEqGt) : w - prOf c m w ∈ (eqGt4 c.z' (-(m - 1))).oneComapEqGt :=
  mem_eqGt_sub_oneComap.2 fun l hl => by
    rcases eq_or_ne l m with rfl | h6
    · rw [map_sub, prOf_eq_prOf, sub_self]
    · rw [map_sub, prOf_eq_zero2 c h6, mem_eqGt_sub_oneComap.1 h l (by omega), sub_self]

theorem prOf_eq2 (h : w ∈ (eqGt4 c.z m).oneComapEqGt) (h' : w ∈ (eqGt4 c.z' (-m)).oneComapEqGt) : prOf c m w = w :=
  (sub_eq_zero.1 (eq_zero90 (sub_prOf_mem_eqGt_add_one_oneComap h) (Submodule.sub_mem _ h' (prOf_mem_eqGt_sub c m w)))).symm

theorem pred_swap_iff_pred {S : M.Sub Unit} : RFiltration.Pred37 (swap c).z (swap c).z' S ↔ RFiltration.Pred37 c.z c.z' S := by
  rw [RFiltration.Pred37, RFiltration.Pred37, add_comm]; rfl

theorem unit_eq_iSup_eqGt (c : OppositePair M) (S : M.Sub Unit) :
    c.eq50 Unit S = ⨆ m : ℤ, ((S ⊓ eqGt4 c.z m) ⊔ eqGt4 c.z (m + 1)) ⊓ eqGt4 c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (boxProd fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [OppositePair.eq50, one, eqGt4, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem prOf_mem_unit_oneComap {S : M.Sub Unit} (h : w ∈ S.oneComapEqGt) (h' : w ∈ (eqGt4 c.z m).oneComapEqGt) : prOf c m w ∈ (c.eq50 Unit S).oneComapEqGt := by
  rw [unit_eq_iSup_eqGt]
  refine oneComap_le_oneComap (le_iSup (fun m => ((S ⊓ eqGt4 c.z m) ⊔ eqGt4 c.z (m + 1)) ⊓ eqGt4 c.z' (-m)) m)
    (mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨mem_oneComap_iff_exists.2 ⟨w, mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨h, h'⟩, ?_⟩, prOf_mem_eqGt_sub c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (sub_prOf_mem_eqGt_add_one_oneComap h')

end ProjLine.NSDimOfEq
end CoreLib
