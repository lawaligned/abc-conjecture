module

public import Arithmetic.CoreLib.JetTheory.ExistsAtBasisVecOneBasisVec
public import Arithmetic.CoreLib.JetTheory.EqZeroOneZeroTor

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

private theorem zero13 (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem inv_zMod_pow_eq {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem perfectRing_imp_fbar (ι : Type) : PerfectRing (ι → Fbar p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := Fbar p) (p := p)).comp_left⟩

private theorem wittVector_fbar_coeff_eq {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (Fbar p)).coeff j = (r : WittVector p (Fbar p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (Fbar p)) - r = (k : WittVector p (Fbar p)) * (p : WittVector p (Fbar p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem eqEq_invFun_one_eq_one (a : ℕ) (u : VecPow p m) : eqEq9 (invFunEqSub a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : fn85 p m) a, (invFunEqSub a u).1 v = v := fun v fn94 => by
    rw [invFun_one_eq_add, mem_one_iff_eq_zero.1 fn94, zero_smul, add_zero]
  refine le_antisymm ?_ fun v fn94 => ⟨v, fn94, fix v fn94⟩
  rintro _ ⟨v, fn94, rfl⟩
  exact (fix v fn94).symm ▸ fn94

private abbrev mapEvalRingHomEq (ξ : WittVector p (ι → Fbar p)) (i : ι) : WittVector p (Fbar p) :=
  WittVector.map (Pi.evalRingHom (fun _ => Fbar p) i) ξ

private def smulBasisVecOne (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → Fbar p) : listVecPowImp p m ι := [(c • basisVec 1, τ), (-(c • basisVec 1), -τ)]

private def ofFnFinAdd (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → Fbar p)) : listVecPowImp p m ι :=
  (List.ofFn fun j : Fin (m + 1) => smulBasisVecOne p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem pred_smulBasis_eq_smul (c : ℤ) (τ : ι → Fbar p) : Pred50 (smulBasisVecOne p m c τ) = fn232 (c • (singleOneDefEqAdd τ - singleOneDefEqAdd (-τ))) (basisVec 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, add_eq_add19, smul_singleOne_eq_single, smul_singleOne_eq_single, neg_smul]
  simp [Pred50, smulBasisVecOne]

private theorem pred_flatten_eq_map (l : List (listVecPowImp p m ι)) : Pred50 l.flatten = (l.map Pred50).sum := by
  induction l with
  | nil => simp [Pred50]
  | cons 𝔴 l ih => rw [List.flatten_cons, pred_add_eq_pred, ih, List.map_cons, List.sum_cons]

private theorem sum_mem_eq_sum2 {J : Type} (s : Finset J) (χ : J → monoidAlgebraDefSingleOne (ι → Fbar p)) (w : VecPow p m) :
    fn232 (∑ j ∈ s, χ j) w = ∑ j ∈ s, fn232 (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_monoidAlgebra_imp_fbar w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_eq_add19, ih]

private theorem pred_ofFn_eq_sumFin [CharP (ι → Fbar p) p] [PerfectRing (ι → Fbar p) p] (h : ℤ) (ξ : WittVector p (ι → Fbar p)) :
    Pred50 (ofFnFinAdd m h ξ) = fn232 (sumFinPowMulSmul (m + 1) h ξ) (basisVec 1) := by
  rw [ofFnFinAdd, pred_flatten_eq_map, List.map_ofFn, List.sum_ofFn, sumFinPowMulSmul, sum_mem_eq_sum2]
  exact Finset.sum_congr rfl fun j _ => pred_smulBasis_eq_smul _ _

namespace ActSysActionStruct
private theorem aux_zero_eq_singleOne : X.aux38 0 = X.singleOneTheoremImpEq 0 := by rw [aux38, zero_smul, zero_eq_singleOne_zero]

private theorem invFun_zero_mul_eqMap (u : VecPow p m) (D : ℕ) (t : (Fbar p)ˣ) :
    X.a (invFunEqSub 0 u) * eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D t) * X.a (invFunEqSub 0 (-u)) = eqMapEndOne ((X.fn261 u).tor p D t) := by
  have lv : X.theorem4 (invFunEqSub 0 u) (X.fn261 0) = X.fn261 u := by
    rw [X.theorem_eq_add_one (eqEq_invFun_one_eq_one 0 u) (u := u) (by rw [invFun_one_eq_add]; simp)]
    simp
  rw [mul_eqMap_tor_eq_eqMap_theorem_tor, ← zero_eq_singleOne_zero, lv, mul_assoc, ← map_mul, ← invFun_add_eq_invFun, add_neg_cancel, invFun_zero_vecPow_eq, map_one, mul_one]

theorem eqMap_eqZero_aux_eq (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : Fbar p) : eqMapEndOne (eqZeroOneZeroTor X.aux38 D w τ) =
    X.fn231 0 ((w * 2⁻¹) • basisVec 1) D τ * X.fn231 0 (-((w * 2⁻¹) • basisVec 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [eqZeroOneZeroTor, h, zero_eq_one6]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (Units.mk0 τ h)) * eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (Units.mk0 (-τ) h')) =
      eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (-1)) * eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [eqZeroOneZeroTor, dite_eq_right h, mulSub, aux_zero_eq_singleOne, aux38, fn231, fn231, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← invFun_zero_mul_eqMap]
  simp only [mul_assoc]
  rw [← mul_assoc (eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (Units.mk0 τ h))), quot]

private theorem defEq_smulBasis_eq_eqMap {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → Fbar p) (D : ℕ) (i : ι) :
    X.defEqPowerOf (smulBasisVecOne p m c τ) D i = eqMapEndOne (eqZeroOneZeroTor X.aux38 D w (τ i)) := by
  rw [eqMap_eqZero_aux_eq, hc, Int.cast_smul_eq_zsmul]
  simp [defEqPowerOf, mapEqGtZeroOne, listVecPowImp.at, smulBasisVecOne]

private theorem defEq_flatten_eq_map (l : List (listVecPowImp p m ι)) (D : ℕ) (i : ι) :
    X.defEqPowerOf l.flatten D i = (l.map fun 𝔴 => X.defEqPowerOf 𝔴 D i).prod := by
  induction l with
  | nil => simp [defEqPowerOf, mapEqGtZeroOne, listVecPowImp.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, defEq_add_eq_defEq, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem defEq_ofFn_eq_eqMap (ξ : WittVector p (ι → Fbar p)) (D : ℕ) (i : ι) :
    X.defEqPowerOf (ofFnFinAdd m h ξ) D i = eqMapEndOne (ofFnFinEq X.aux38 D (mapEvalRingHomEq ξ i)) := by
  rw [ofFnFinAdd, defEq_flatten_eq_map, ofFnFinEq, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.defEq_smulBasis_eq_eqMap (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [inv_zMod_pow_eq hh]; push_cast; rfl) _ D i

section Sec28
variable [CharP (ι → Fbar p) p] [PerfectRing (ι → Fbar p) p]
include hh

private theorem existsAt_eq_gt_eqMap2 (ξ : WittVector p (ι → Fbar p)) (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) :
    ExistsAtTopDiv p (fun D i => eqMapEndOne (ofFnFinEq X.aux38 D (mapEvalRingHomEq ξ i)) • X.eq31 (fn232 χ (basisVec 1)) D i)
      (X.eq31 (fn232 (sumFinPowMulSmul (m + 1) h ξ + χ) (basisVec 1))) := by
  simpa only [X.defEq_ofFn_eq_eqMap hh, pred_ofFn_eq_sumFin, add_eq_add19] using X.existsAt_eq_gt_defEq_smul_pred_add (ofFnFinAdd m h ξ) (fn232 χ (basisVec 1))

private theorem existsAt_eq_gt_eqMap_ofFn_aux_mapEval (ξ : WittVector p (ι → Fbar p)) :
    ExistsAtTopDiv p (fun D i => eqMapEndOne (ofFnFinEq X.aux38 D (mapEvalRingHomEq ξ i)) • (X.aux38 0).up) (X.eq31 (fn232 (sumFinPowMulSmul (m + 1) h ξ) (basisVec 1))) := by
  simpa only [zero_monoidAlgebra_imp_fbar, zero_impFbar_eq_basisVec, add_zero, aux_zero_eq_singleOne, singleOne_eq_basisVec] using X.existsAt_eq_gt_eqMap2 hh ξ 0

private theorem existsAt_eq_gt_eqMap3 (hp : p ≠ 2) (ξ ε : WittVector p (ι → Fbar p)) :
    ExistsAtTopDiv p (fun D i => eqMapEndOne (ofFnFinEq X.aux38 D (mapEvalRingHomEq (ξ + ε) i)) • (X.aux38 0).up)
      fun D i => eqMapEndOne (ofFnFinEq X.aux38 D (mapEvalRingHomEq ξ i)) • eqMapEndOne (ofFnFinEq X.aux38 D (mapEvalRingHomEq ε i)) • (X.aux38 0).up :=
  ((X.existsAt_eq_gt_eqMap_ofFn_aux_mapEval hh (ξ + ε)).trans (X.existsAt_basisVec_one_basisVec (sumFin_add_sub_sumFin hp hh ξ ε))).trans
    ((((X.existsAt_eq_gt_eqMap_ofFn_aux_mapEval hh ε).smul _).trans (X.existsAt_eq_gt_eqMap2 hh ξ _)).symm)
end Sec28

variable (hp : p ≠ 2)
include hp
theorem existsAt_eq_wittVector_fbar : ExistsAtTopDiv p (ι := WittVector p (Fbar p) × WittVector p (Fbar p))
    (fun D q => eqMapEndOne ((ofFnFinEq X.aux38 D q.2)⁻¹ * (ofFnFinEq X.aux38 D q.1)⁻¹ * ofFnFinEq X.aux38 D (q.1 + q.2)) • (X.aux38 0).up)
    fun _ _ => (X.aux38 0).up := by
  obtain ⟨h, hh⟩ := zero13 hp (m + 1)
  have := perfectRing_imp_fbar (p := p) (WittVector p (Fbar p) × WittVector p (Fbar p))
  let ξ : WittVector p (WittVector p (Fbar p) × WittVector p (Fbar p) → Fbar p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (Fbar p) × WittVector p (Fbar p) → Fbar p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, mapEvalRingHomEq ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, mapEvalRingHomEq ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have h6 : ∀ q, mapEvalRingHomEq (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.existsAt_eq_gt_eqMap3 hh hp ξ ε).smul fun D q => eqMapEndOne ((ofFnFinEq X.aux38 D q.2)⁻¹ * (ofFnFinEq X.aux38 D q.1)⁻¹)
  simp only [hξ, hε, h6, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem existsAt_eq_unit_eq (r : ℤ) :
    ExistsAtTopDiv p (ι := Unit) (fun D _ => eqMapEndOne (ofFnFinEq X.aux38 D r) • (X.aux38 0).up) fun _ _ => (X.aux38 r).up := by
  obtain ⟨h, hh⟩ := zero13 hp (m + 1)
  have := perfectRing_imp_fbar (p := p) Unit
  have key := (X.existsAt_eq_gt_eqMap_ofFn_aux_mapEval hh (r : WittVector p (Unit → Fbar p))).trans (X.existsAt_basisVec_one_basisVec (sumFin_wittVector_sub_smul hp hh r))
  rw [smul_singleOne_eq_single] at key
  simpa only [map_intCast, aux38, Int.cast_smul_eq_zsmul] using key.trans (X.existsAt_single_one_imp _)

theorem existsAt_eq_gt_eqMap : ExistsAtTopDiv p (ι := ℤ) (fun D z => eqMapEndOne (ofFnFinEq X.aux38 D z) • (X.aux38 0).up) fun _ z => (X.aux38 z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ExistsAtTopDiv.aux207 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (ExistsAtTopDiv.aux409 fun D z => ?_).trans (((X.existsAt_eq_unit_eq hp j.val).comp fun _ _ => ()).trans (ExistsAtTopDiv.aux409 fun D z => ?_))
  · rw [ofFn_eq_ofFn_field X.aux38 D (wittVector_fbar_coeff_eq (res z))]
  · rw [res z]
end ActSysActionStruct

end CoreLib.JetTheory
