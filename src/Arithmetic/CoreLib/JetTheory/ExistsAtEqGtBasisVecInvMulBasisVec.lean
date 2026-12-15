module

public import Arithmetic.CoreLib.JetTheory.SingleOneTorInv
import Arithmetic.CoreLib.JetTheory.ExistsStructFbar

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
open Classical in
def fn231 (a : ℕ) (u : VecPow p m) (D : ℕ) (t : Fbar p) : carrierEqAbs (Ω.Sub Unit) :=
  if h : t = 0 then 1 else eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (Units.mk0 t h))⁻¹ * X.a (invFunEqSub a u) *
    eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (Units.mk0 t h))
theorem zero_eq_one6 (a : ℕ) (u : VecPow p m) (D : ℕ) : X.fn231 a u D 0 = 1 := dite_eq_left rfl
private theorem eq_eqMap_singleOne_tor (a : ℕ) (u : VecPow p m) (D : ℕ) (t : (Fbar p)ˣ) :
    X.fn231 a u D t = eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D t)⁻¹ * X.a (invFunEqSub a u) * eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D t) := by
  rw [fn231, dite_eq_right t.ne_zero, Units.mk0_val]
theorem zero_eq_one5 (a D : ℕ) (t : Fbar p) : X.fn231 a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.zero_eq_one6 a 0 D
  · rw [eq_eqMap_singleOne_tor, invFun_zero_vecPow_eq, map_one, mul_one, map_inv, inv_mul_cancel]
theorem add_eq_mul2 (a : ℕ) (u u' : VecPow p m) (D : ℕ) (t : Fbar p) :
    X.fn231 a (u + u') D t = X.fn231 a u D t * X.fn231 a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [zero_eq_one6, mul_one]
  · simp only [eq_eqMap_singleOne_tor, invFun_add_eq_invFun, map_mul, map_inv eqMapEndOne]
    group
theorem eqMap_singleOne_tor_inv (a : ℕ) (u : VecPow p m) (D : ℕ) (r : (Fbar p)ˣ) (t : Fbar p) :
    eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D r)⁻¹ * X.fn231 a u D t * eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D r) = X.fn231 a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, zero_eq_one6, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [eq_eqMap_singleOne_tor, map_mul, map_inv eqMapEndOne]
    group
private theorem smul_eq_eqMap_singleOne (a : ℕ) (u : VecPow p m) (D : ℕ) (t : (Fbar p)ˣ) {N : Struct50 p m} (h : OrAtTopDef N)
    (hN : Pred35 (Finsupp.single a 1) N) :
    X.fn231 a u D t • X.ζ N = eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D t)⁻¹ • X.ζ (eqEq9 (invFunEqSub a u) N) := by
  rw [eq_eqMap_singleOne_tor, mul_smul, mul_smul, NSExistsStructFbar.eqMap_tor_smul_eq (n := X.singleOneTheoremImpEq a) (X.toLp_pred h hN), X.smul_eq_eqEq _ h]
theorem smul_eq8 (a : ℕ) (u : VecPow p m) (D : ℕ) (t : Fbar p) {N : Struct50 p m} (h : OrAtTopDef N) (hN : N ≤ hyp 1 a) :
    X.fn231 a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [zero_eq_one6, one_smul]
  · rw [X.smul_eq_eqMap_singleOne a u D t h (NSExistsStructFbar.pred_single_one hN), NSExistsStructFbar.eqEq_invFun_eq2 u hN]
    exact NSExistsStructFbar.eqMap_tor_inv_smul (X.toLp_pred h (NSExistsStructFbar.pred_single_one hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem basisVec_smul_field_zero (D : ℕ) (t : (Fbar p)ˣ) : X.fn231 a (basisVec b) D t • X.ζ (field27 i a b 0) = X.singleOneTorInv i a b 1 D t ∧
    (X.fn231 a (basisVec b) D t)⁻¹ • X.ζ (field27 i a b 0) = X.singleOneTorInv i a b (-1) D t := by
  have key : ∀ q, X.fn231 a (q • basisVec b) D t • X.ζ (field27 i a b 0) = X.singleOneTorInv i a b q D t := fun q => by
    rw [X.smul_eq_eqMap_singleOne _ _ _ _ (.inl (NSExistsStructFbar.field175 _ _ _ _)) (NSExistsStructFbar.pred_field_zero_zMod _), NSExistsStructFbar.eqEq_invFun_smul_basisVec h, zero_add, singleOneTorInv]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← add_eq_mul2, add_neg_cancel, zero_eq_one5]
private theorem singleOne_mul_eq_eqMap (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (Fbar p)ˣ) :
    X.singleOneTorInv i a b s D (t * r) = eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D r)⁻¹ • X.singleOneTorInv i a b s D t := by
  simp only [singleOneTorInv, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem existsAt_single_one_field2 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.ExistsAtToLpUnit (Finsupp.single a 1) (field27 i a b s) := NSExistsStructFbar.existsAt_single_one_field2 X h hs
theorem existsAt4 : X.ExistsAtEqFbar i a b := NSExistsStructFbar.existsAt4 X hi h
private theorem existsAt_eq_gt_basisVec (s t r : ι → (Fbar p)ˣ) (hr : ∀ x, (s x : Fbar p) + t x = r x) :
    ExistsAtTopDiv p (fun D x => ((X.fn231 a (basisVec b) D (t x))⁻¹ * X.fn231 a (basisVec b) D (r x) * (X.fn231 a (basisVec b) D (s x))⁻¹) •
      X.ζ (field27 i a b 0)) fun _ _ => X.ζ (field27 i a b 0) := by
  have one : ∀ x, ((s x / r x : (Fbar p)ˣ) : Fbar p) + (t x / r x : (Fbar p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.existsAt4 hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (r x))⁻¹).smul fun D x => (X.fn231 a (basisVec b) D (t x))⁻¹
  refine (ExistsAtTopDiv.aux409 fun D x => ?_).trans (base.trans (.aux409 fun D x => ?_))
  · have e := X.singleOne_mul_eq_eqMap (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.basisVec_smul_field_zero h D (s x)).2, e, X.eq_eqMap_singleOne_tor a _ D (r x), mul_smul, mul_smul, map_inv eqMapEndOne,
      smul_inv_smul]
  · rw [← singleOne_mul_eq_eqMap, div_mul_cancel, ← (X.basisVec_smul_field_zero h D (t x)).1, inv_smul_smul]
theorem existsAt_eq_gt_basisVec_inv_mul_basisVec (s t : ι → Fbar p) (hst : ∀ x, s x + t x ≠ 0) :
    ExistsAtTopDiv p (fun D x => ((X.fn231 a (basisVec b) D (t x))⁻¹ * X.fn231 a (basisVec b) D (s x + t x) * (X.fn231 a (basisVec b) D (s x))⁻¹) •
      X.ζ (field27 i a b 0)) fun _ _ => X.ζ (field27 i a b 0) := by
  refine ExistsAtTopDiv.aux207 (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases tendstoAtTop : J
  · refine .aux409 fun D x => ?_
    rcases x.2.mpr tendstoAtTop with e | e <;> simp [e, zero_eq_one6]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => tendstoAtTop (x.2.mp e)
    exact X.existsAt_eq_gt_basisVec hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end ActSysActionStruct

end CoreLib.JetTheory
