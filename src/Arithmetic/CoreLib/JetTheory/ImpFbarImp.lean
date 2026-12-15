module

public import Arithmetic.CoreLib.JetTheory.ExistsAtSingleOneZeroPowerOf
public import Arithmetic.CoreLib.JetTheory.SingleOneDefEqAdd
import Arithmetic.CoreLib.JetTheory.PowerOfEqZeroOneSmulPowerOf

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

abbrev impFbarImp (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → Fbar p) →₀ VecPow p m
def Pred50 (𝔴 : listVecPowImp p m ι) : impFbarImp p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def logRatio (x : impFbarImp p m ι) : listVecPowImp p m ι := x.support.toList.map fun t => (x t, t)
def fn232 (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) (w : VecPow p m) : impFbarImp p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem pred_logRatio_eq (x : impFbarImp p m ι) : Pred50 (logRatio x) = x := by
  rw [Pred50, logRatio, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem pred_add_eq_pred (𝔴 h6 : listVecPowImp p m ι) : Pred50 (𝔴 ++ h6) = Pred50 𝔴 + Pred50 h6 := by simp [Pred50]
theorem add_eq_add19 (χ χ' : monoidAlgebraDefSingleOne (ι → Fbar p)) (w : VecPow p m) : fn232 (χ + χ') w = fn232 χ w + fn232 χ' w := by
  ext1 t
  simp [fn232, add_smul]
theorem sub_eq_sub8 (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) (w : VecPow p m) : fn232 (-χ) w = -fn232 χ w := by
  ext1 t
  simp [fn232]
theorem zero_monoidAlgebra_imp_fbar (w : VecPow p m) : fn232 (0 : monoidAlgebraDefSingleOne (ι → Fbar p)) w = 0 := by simp [fn232]
theorem smul_singleOne_eq_single (z : ℤ) (t : ι → Fbar p) (w : VecPow p m) : fn232 (z • singleOneDefEqAdd t) w = Finsupp.single t (z • w) := by
  simp [fn232, singleOneDefEqAdd]
theorem pred_eq_single_one (l : VecPow p m × (ι → Fbar p)) (𝔴 : listVecPowImp p m ι) : Pred50 (l :: 𝔴) = Finsupp.single l.2 l.1 + Pred50 𝔴 := by
  simp [Pred50]
theorem eq_coeff_smul (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) (w : VecPow p m) (t : ι → Fbar p) : fn232 χ w t = χ.coeff t • w := rfl
theorem singleOne_mul_eq_mapDomain (s : ι → Fbar p) (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) (w : VecPow p m) :
    fn232 (singleOneDefEqAdd s * χ) w = (fn232 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [zero_monoidAlgebra_imp_fbar]
  | add χ χ' h h' => rw [mul_add, add_eq_add19, add_eq_add19, Finsupp.mapDomain_add, h, h']
  | single t z => simp [fn232, singleOneDefEqAdd, MonoidAlgebra.single_mul_single]
theorem one_eq6 {x : impFbarImp p m ι} {l : VecPow p m × (ι → Fbar p)} (h : l ∈ logRatio x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem basisVec_add_impFbar_eq {a b : ℕ} (hab : a ≠ b) (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) {y : impFbarImp p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → Fbar p) : (fn232 χ (basisVec b) + y : impFbarImp p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, eq_coeff_smul, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem pred_map_eq_gt (s : ι → Fbar p) (𝔴 : listVecPowImp p m ι) :
    Pred50 (𝔴.map fun l => (l.1, s * l.2)) = (Pred50 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [Pred50]
  | cons l 𝔴 ih => rw [List.map_cons, pred_eq_single_one, pred_eq_single_one, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def Pred33 (a b : ℕ) : impFbarImp p m ι →+ impFbarImp p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVec b : VecPow p m)).toAddMonoidHom
private theorem pred_eq_smul_basisVec (a b : ℕ) (x : impFbarImp p m ι) (t : ι → Fbar p) : Pred33 a b x t = x t a • basisVec b := rfl
private theorem pred_flatMap_eq_gt (a b : ℕ) (s : ι → Fbar p) (𝔴 : listVecPowImp p m ι) :
    Pred50 (𝔴.flatMap fun l => [l, (l.1 a • basisVec b, s * l.2)]) = Pred50 𝔴 + (Pred33 a b (Pred50 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [Pred50]
  | cons l 𝔴 ih =>
    have h : Pred33 a b (Finsupp.single l.2 l.1 : impFbarImp p m ι) = Finsupp.single l.2 (l.1 a • basisVec b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, pred_add_eq_pred, ih, pred_eq_single_one, pred_eq_single_one, pred_eq_single_one, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show Pred50 ([] : listVecPowImp p m ι) = 0 from rfl]
    abel

namespace ActSysActionStruct
private theorem existsAt_powerOf_logRatio_powerOf (x : impFbarImp p m ι) (t : ι → Fbar p) :
    ExistsAtTopDiv p (X.powerOfTheoremDefEq (logRatio x)) (X.powerOfTheoremDefEq ((x t, t) :: logRatio (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine ExistsAtTopDiv.aux409 fun D i => ?_
    rw [powerOf_eq_zero_one_smul_powerOf, ht, zero_eq_one5, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : logRatio (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [logRatio, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, logRatio]
    refine X.existsAt_powerOf (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem existsAt_powerOf_logRatio_pred (𝔴 : listVecPowImp p m ι) : ExistsAtTopDiv p (X.powerOfTheoremDefEq 𝔴) (X.powerOfTheoremDefEq (logRatio (Pred50 𝔴))) := by
  induction 𝔴 with
  | nil => exact ExistsAtTopDiv.aux409 fun D i => by simp [Pred50, logRatio]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.existsAt_powerOf_logRatio_powerOf (Pred50 𝔴) l.2)).smul fun D i => X.fn231 0 l.1 D (l.2 i)
    refine ((ExistsAtTopDiv.aux409 fun D i => X.powerOf_eq_zero_one_smul_powerOf l 𝔴 D i).trans h).trans
      ((ExistsAtTopDiv.aux409 fun D i => ?_).trans (X.existsAt_powerOf_logRatio_powerOf (Pred50 (l :: 𝔴)) l.2).symm)
    rw [pred_eq_single_one, powerOf_eq_zero_one_smul_powerOf, powerOf_eq_zero_one_smul_powerOf, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, add_eq_mul2, mul_smul]
theorem existsAt_powerOf2 {𝔴 h6 : listVecPowImp p m ι} (h : Pred50 𝔴 = Pred50 h6) : ExistsAtTopDiv p (X.powerOfTheoremDefEq 𝔴) (X.powerOfTheoremDefEq h6) :=
  (X.existsAt_powerOf_logRatio_pred 𝔴).trans (h ▸ (X.existsAt_powerOf_logRatio_pred h6).symm)
def defEqLogRatioDef (x : impFbarImp p m ι) : ℕ → ι → carrierEqAbs (Ω.Sub Unit) := X.defEqPowerOf (logRatio x)
def eq31 (x : impFbarImp p m ι) : ℕ → ι → Ω.F := X.powerOfTheoremDefEq (logRatio x)
theorem existsAt_powerOf_pred (𝔴 : listVecPowImp p m ι) : ExistsAtTopDiv p (X.powerOfTheoremDefEq 𝔴) (X.eq31 (Pred50 𝔴)) := X.existsAt_powerOf2 (pred_logRatio_eq _).symm
theorem zero_impFbar_eq_basisVec (D : ℕ) (i : ι) : X.eq31 (0 : impFbarImp p m ι) D i = X.ζ (fn287 (basisVec 0)) := by
  simp [eq31, logRatio, powerOf_listVec_eq_basisVec]
theorem existsAt_eq_gt_defEq_smul_pred_add (𝔴 : listVecPowImp p m ι) (x : impFbarImp p m ι) : ExistsAtTopDiv p (fun D i => X.defEqPowerOf 𝔴 D i • X.eq31 x D i) (X.eq31 (Pred50 𝔴 + x)) :=
  (ExistsAtTopDiv.aux409 fun D i => (X.powerOf_add_eq_defEq 𝔴 (logRatio x) D i).symm).trans (X.existsAt_powerOf2 (by rw [pred_add_eq_pred, pred_logRatio_eq, pred_logRatio_eq]))
theorem existsAt_eq_gt_defEq (x y : impFbarImp p m ι) : ExistsAtTopDiv p (fun D i => X.defEqLogRatioDef x D i • X.eq31 y D i) (X.eq31 (x + y)) := by
  simpa only [pred_logRatio_eq, defEqLogRatioDef] using X.existsAt_eq_gt_defEq_smul_pred_add (logRatio x) y
theorem defEq_smul_eq (x : impFbarImp p m ι) (D : ℕ) (i : ι) {N : Struct50 p m} (h : OrAtTopDef N) (hN : N ≤ hyp 1 0) :
    X.defEqLogRatioDef x D i • X.ζ N = X.ζ N := by
  rw [defEqLogRatioDef]
  induction logRatio x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [defEq_eq_zero_one, mul_smul, ih, X.smul_eq8 0 _ D _ h hN]
theorem existsAt_single_one_imp (w : VecPow p m) : ExistsAtTopDiv p (X.eq31 (Finsupp.single (1 : ι → Fbar p) w)) fun _ _ => (X.fn261 w).up := by
  have h : Pred50 [(w, (1 : ι → Fbar p))] = Finsupp.single 1 w := by simp [Pred50]
  refine (h ▸ (X.existsAt_powerOf_pred [(w, 1)]).symm).trans (ExistsAtTopDiv.aux409 fun D i => ?_)
  have h1 : Units.mk0 (1 : Fbar p) one_ne_zero = 1 := Units.ext rfl
  rw [powerOf_eq_zero_one_smul_powerOf, powerOf_listVec_eq_basisVec]
  change X.fn231 0 w D 1 • _ = _
  rw [fn231, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.smul_eq_eqEq _ (orAt2 _), eqEq_eq_one, invFun_one_eq_add, Finsupp.single_eq_same, one_smul]
  rfl
theorem over3 {𝒩 : Set (Struct50 p m)} {W : Struct50 p m} (hW : ∀ u ∈ W, fn287 (basisVec 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : impFbarImp p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.eq31 x D i) := by
  refine X.over_powerOf hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact one_eq6 hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) {y : impFbarImp p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem existsAt_eq_gt_eqMap_singleOne_tor_smul (r : ι → (Fbar p)ˣ) : ExistsAtTopDiv p (fun D i => eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (r i)) • X.eq31 (fn232 χ (basisVec a) + y) D i)
    (X.eq31 (fn232 (singleOneDefEqAdd (fun i => (r i : Fbar p)) * χ) (basisVec a) + y)) := by
  have c₁ : ∀ D i, OneMapEndEq (X.toLpDefSingleOne (Finsupp.single 0 1 + Finsupp.single a 1)) (X.defEqLogRatioDef (fn232 χ (basisVec a)) D i) :=
    X.oneMap_toLp_defEq fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [one_eq6 hx, eq_coeff_smul, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, OneMapEndEq (X.singleOneTheoremImpEq a) (X.defEqLogRatioDef y D i) := X.oneMap_toLp_defEq fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [one_eq6 hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : ExistsAtTopNamespace (X.singleOneTheoremImpEq 0) p (X.eq31 y) := X.existsAt_singleOne_zero_powerOf _
  have e3 : ExistsAtTopNamespace (X.singleOneTheoremImpEq a) p (X.eq31 y) :=
    (ExistsAtTopNamespace.aux313 fun _ _ => X.toLp_pred (orAt2 (basisVec 0)) (pred_basisVec_vecPow _ 0)).existsAt_eq_gt_smul c₂
  have fix : ∀ D i, eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (r i)) • X.eq31 y D i = X.eq31 y D i := fun D i => by
    rw [eq31, powerOf_eq_defEq_smul, ← mul_smul, ← defEqLogRatioDef, ← (c₂ D i).mul_eqMap_tor_eq, mul_smul, singleOneTheoremImpEq, eqMap_toLp_tor_smul]
  have q₀ := (X.existsAt_singleOne_zero_powerOf (logRatio (fn232 χ (basisVec a) + y))).existsAt2 (X.existsAt_eq_gt_defEq _ y).symm
  have h8 := existsAt_toLp_add ((existsAt_toLp_add y₀ e3).existsAt_eq_gt_smul c₁) (existsAt_toLp_sub q₀)
  rw [add_neg_cancel_comm] at h8
  have s₁ := ((existsAt_eq_gt_eqMap_toLp_add_tor q₀ h8 r).smul fun D i => eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (r i))⁻¹).symm
  have s₂ := (existsAt_eq_gt_eqMap_toLp_add_tor y₀ e3 r).smul fun D i => eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (r i))⁻¹ * X.defEqLogRatioDef (fn232 χ (basisVec a)) D i
  have s₃ := X.existsAt_eq_gt_defEq_smul_pred_add ((logRatio (fn232 χ (basisVec a))).map fun x => (x.1, (fun i => (r i : Fbar p)) * x.2)) y
  rw [pred_map_eq_gt, pred_logRatio_eq, ← singleOne_mul_eq_mapDomain] at s₃
  refine ((X.existsAt_eq_gt_defEq _ y).symm.smul _).trans (((ExistsAtTopDiv.aux409 fun D i => ?_).trans s₁).trans
    (((ExistsAtTopDiv.aux409 fun D i => ?_).trans s₂).trans ((ExistsAtTopDiv.aux409 fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.defEqLogRatioDef _ D i), ← (c₁ D i).mul_eqMap_tor_eq, mul_smul]
  · rw [map_mul, mul_smul (eqMapEndOne _) (eqMapEndOne _), ← X.eqMap_singleOne_zero_tor, mul_smul _ (eqMapEndOne _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem existsAt_eq_gt_basisVec_smul_basisVec_add (hb : b ≠ 0) (hab : a ≠ b) (s : ι → Fbar p) :
    ExistsAtTopDiv p (fun D i => X.fn231 a (basisVec b) D (s i) • X.eq31 (fn232 χ (basisVec a) + y) D i)
      (X.eq31 (fn232 χ (basisVec a) + (fn232 (singleOneDefEqAdd s * χ) (basisVec b) + y))) := by
  classical
  let r : ι → (Fbar p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → Fbar p := fun i => if s i = 0 then 0 else 1
  let g : ι → carrierEqAbs (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (invFunEqSub a (basisVec b))
  have hs : singleOneDefEqAdd ε * singleOneDefEqAdd (fun i => (r i : Fbar p)) = singleOneDefEqAdd s := by
    rw [singleOneDefEqAdd, singleOneDefEqAdd, MonoidAlgebra.single_mul_single, one_mul, singleOneDefEqAdd]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.fn231 a (basisVec b) D (s i) =
      (eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (r i)))⁻¹ * g i * eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [fn231, r, g, h]
  have hy' := basisVec_add_impFbar_eq hab (singleOneDefEqAdd s * χ) hy
  set χ' := singleOneDefEqAdd (fun i => (r i : Fbar p)) * χ with hχ'
  have hc : Pred33 a b (fn232 χ' (basisVec a) + y) = fn232 χ' (basisVec b) := by
    ext1 t
    rw [pred_eq_smul_basisVec, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, eq_coeff_smul, eq_coeff_smul, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.existsAt_eq_gt_eqMap_singleOne_tor_smul ha χ hy r).smul fun _ i => g i
  have s₂ := X.existsAt_powerOf_pred ((logRatio (fn232 χ' (basisVec a) + y)).flatMap fun l => [l, (l.1 a • basisVec b, ε * l.2)])
  rw [pred_flatMap_eq_gt, pred_logRatio_eq, hc, ← singleOne_mul_eq_mapDomain, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((ExistsAtTopDiv.aux409 fun D i => X.eq_zero_one_invFun ha hb hab s _ D i).trans s₂)).trans (X.existsAt_eq_gt_eqMap_singleOne_tor_smul ha χ hy' r).symm
  refine (ExistsAtTopDiv.aux409 fun D i => ?_).trans ((s₃.smul fun D i => (eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (r i)))⁻¹).trans
    (ExistsAtTopDiv.aux409 fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem existsAt_eq_gt_basisVec_inv_smul_basisVec (hb : b ≠ 0) (hab : a ≠ b) (s : ι → Fbar p) :
    ExistsAtTopDiv p (fun D i => (X.fn231 a (basisVec b) D (s i))⁻¹ • X.eq31 (fn232 χ (basisVec a) + y) D i)
      (X.eq31 (fn232 χ (basisVec a) + (fn232 (-(singleOneDefEqAdd s * χ)) (basisVec b) + y))) := by
  have hy' := basisVec_add_impFbar_eq hab (-(singleOneDefEqAdd s * χ)) hy
  have h := X.existsAt_eq_gt_basisVec_smul_basisVec_add ha χ hy' hb hab s
  rw [sub_eq_sub8, add_neg_cancel_left, ← sub_eq_sub8] at h
  exact (h.smul fun D i => (X.fn231 a (basisVec b) D (s i))⁻¹).symm.trans (ExistsAtTopDiv.aux409 fun D i => inv_smul_smul _ _)
end ActSysActionStruct

end CoreLib.JetTheory
