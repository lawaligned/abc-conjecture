module

public import Arithmetic.CoreLib.JetTheory.ListVecPowImp
public import Arithmetic.CoreLib.JetTheory.StabStepAnd
import Arithmetic.CoreLib.JetTheory.IdemEqAtTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
open Classical in
def fn235 (D : ℕ) : VecPow p m → List (VecPow p m × Fbar p) → (LabelledNetwork Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then fn235 D v 𝔴 else
      ((X.fn261 v).tor p D (Units.mk0 _ h))⁻¹ * (X.fn261 (v + l.1)).tor p D (Units.mk0 _ h) * fn235 D (v + l.1) 𝔴
open Classical in
def _root_.CoreLib.JetTheory.fn149 (𝔴 : List (VecPow p m × Fbar p)) : VecPow p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem eq467 (D : ℕ) (v : VecPow p m) {l : VecPow p m × Fbar p} (h : l.2 = 0) (𝔴 : List (VecPow p m × Fbar p)) :
    X.fn235 D v (l :: 𝔴) = X.fn235 D v 𝔴 := dite_eq_left h
private theorem eq_tor_mk0_inv (D : ℕ) (v : VecPow p m) {l : VecPow p m × Fbar p} (h : l.2 ≠ 0) (𝔴 : List (VecPow p m × Fbar p)) :
    X.fn235 D v (l :: 𝔴) = ((X.fn261 v).tor p D (Units.mk0 _ h))⁻¹ * (X.fn261 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.fn235 D (v + l.1) 𝔴 := dite_eq_right h
private theorem eq485 {l : VecPow p m × Fbar p} (h : l.2 = 0) (𝔴 : List (VecPow p m × Fbar p)) :
    fn149 (l :: 𝔴) = fn149 𝔴 := by simp [fn149, h]
private theorem eq_one_add {l : VecPow p m × Fbar p} (h : l.2 ≠ 0) (𝔴 : List (VecPow p m × Fbar p)) :
    fn149 (l :: 𝔴) = l.1 + fn149 𝔴 := by simp [fn149, h]
private theorem powerOf_eq_zero_one (D : ℕ) (l : VecPow p m × Fbar p) (𝔴 : List (VecPow p m × Fbar p)) :
    X.powerOf D (l :: 𝔴) = X.fn231 0 l.1 D l.2 • X.powerOf D 𝔴 := by
  rw [powerOf, powerOf, ← mul_smul, mapEqGtZeroOne, mapEqGtZeroOne, List.map_cons, List.prod_cons]

private theorem invFun_zero_mul_zero (D : ℕ) (v w : VecPow p m) {t : Fbar p} (h : t ≠ 0) : X.a (invFunEqSub 0 v) * X.fn231 0 w D t =
    eqMapEndOne (((X.fn261 v).tor p D (Units.mk0 _ h))⁻¹ * (X.fn261 (v + w)).tor p D (Units.mk0 _ h)) * X.a (invFunEqSub 0 (v + w)) := by
  rw [fn231, dite_eq_right h, ← map_inv ((X.singleOneTheoremImpEq 0).tor p D), ← mul_assoc, ← mul_assoc, X.mul_eqMap_tor_eq_eqMap_theorem_tor,
    mul_assoc _ (X.a (invFunEqSub 0 v)), ← map_mul X.a, ← invFun_add_eq_invFun, mul_assoc, X.mul_eqMap_tor_eq_eqMap_theorem_tor, theorem_invFun_zero_singleOne, theorem_invFun_zero_singleOne, map_inv,
    map_mul eqMapEndOne, mul_assoc]

theorem invFun_zero_smul_powerOf (D : ℕ) (v : VecPow p m) (𝔴 : List (VecPow p m × Fbar p)) :
    X.a (invFunEqSub 0 v) • X.powerOf D 𝔴 = eqMapEndOne (X.fn235 D v 𝔴) • (X.fn261 (v + fn149 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (invFunEqSub 0 v) • (1 : carrierEqAbs _) • X.ζ (fn287 (basisVec 0)) = eqMapEndOne 1 • (X.fn261 (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, invFun_zero_smul_basisVec]
  | cons l 𝔴 ih =>
    rw [powerOf_eq_zero_one]
    by_cases h : l.2 = 0
    · rw [eq467 X D v h, eq485 h, h, zero_eq_one6, one_smul, ih]
    · rw [eq_tor_mk0_inv X D v h, eq_one_add h, ← mul_smul, invFun_zero_mul_zero X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem powerOf_eq_eqMap_zero (D : ℕ) (𝔴 : List (VecPow p m × Fbar p)) :
    X.powerOf D 𝔴 = eqMapEndOne (X.fn235 D 0 𝔴) • (X.fn261 (fn149 𝔴)).up := by
  have h := X.invFun_zero_smul_powerOf D 0 𝔴
  rwa [invFun_zero_vecPow_eq, map_one, one_smul, zero_add] at h

private theorem mem31 {W : Struct50 p m} {𝔴 : List (VecPow p m × Fbar p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : fn149 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem finSystem_one {𝒩 : Set (Struct50 p m)} {W : Struct50 p m} (hW : ∀ u ∈ W, fn287 (basisVec 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (VecPow p m × Fbar p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : VecPow p m} (fn94 : v ∈ W) :
    X.FinSystemZeroFbarHomTov747052 𝒩 (X.fn235 D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.FinSystemZeroFbarHomTov747052 𝒩 ((X.fn261 u).tor p D t).1 := fun u hu t =>
    FinSystemZeroFbarHomTov747052.aux43 (N := X.fn261 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact FinSystemZeroFbarHomTov747052.one_one
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem fn94 (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [eq467 X D v h0]; exact ih fn94
    · rw [eq_tor_mk0_inv X D v h0]; exact ((tor v fn94 _).inv2.mul (tor _ hl _)).mul (ih hl)

theorem over_powerOf {𝒩 : Set (Struct50 p m)} {W : Struct50 p m} (hW : ∀ u ∈ W, fn287 (basisVec 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (VecPow p m × Fbar p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.powerOf D 𝔴) := by
  rw [powerOf_eq_eqMap_zero]
  exact Over.twistBy (finSystem_one X hW hH D h (zero_mem _)) (Over.zeta (hW _ (mem31 h)))

section Within
variable {π : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m}

private theorem map_eq_gt_one_eq (𝔴 : List (VecPow p m × Fbar p)) : fn149 (𝔴.map fun l => (π l.1, l.2)) = π (fn149 𝔴) := by
  rw [fn149, fn149, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem auxTheorem_stabStep_map_eq (hπ : IdemEqAtTop π) (D : ℕ) (v : VecPow p m) (𝔴 : List (VecPow p m × Fbar p)) :
    (X.auxTheoremVecPow hπ).StabStepOneAnd (X.fn235 D v 𝔴) (X.fn235 D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .one_one
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [eq467 X D v h, eq467 X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [eq_tor_mk0_inv X D v h, eq_tor_mk0_inv X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.auxTheorem_stabStep_tor hπ v D _).inv2.mul (X.auxTheorem_stabStep_tor hπ _ D _)).mul (ih _)

private theorem auxTheorem_tendstoEq_powerOf_map (hπ : IdemEqAtTop π) (D : ℕ) (𝔴 : List (VecPow p m × Fbar p)) :
    (X.auxTheoremVecPow hπ).TendstoEqGtSpreadStep (X.powerOf D 𝔴) (X.powerOf D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := auxTheorem_stabStep_map_eq X hπ D 0 𝔴
  rw [map_zero] at h
  rw [powerOf_eq_eqMap_zero, powerOf_eq_eqMap_zero, map_eq_gt_one_eq]
  exact .twistBy h.1 h.2 (X.auxTheorem_tendstoEq hπ _)

private def oneEq (z : List ((VecPow p m × (ι → Fbar p)) × ℕ)) : List (ℕ × (ι → Fbar p)) := z.map fun q => (q.2, q.1.2)

private theorem auxTheorem_tendstoEq_powerOf_mapEq (hπ : IdemEqAtTop π) {z : List ((VecPow p m × (ι → Fbar p)) × ℕ)}
    (hz : ∀ q ∈ z, π (basisVec q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.auxTheoremVecPow hπ).TendstoEqGtSpreadStep (X.powerOfTheoremDefEq (mapEqGtBasisVecOne p m (oneEq z)) D i) (X.powerOfTheoremDefEq (z.map Prod.fst) D i) := by
  have e : ((mapEqGtBasisVecOne p m (oneEq z)).at i).map (fun l => (π l.1, l.2)) =
      (listVecPowImp.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [listVecPowImp.at, mapEqGtBasisVecOne, oneEq, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := auxTheorem_tendstoEq_powerOf_map X hπ D ((mapEqGtBasisVecOne p m (oneEq z)).at i)
  rwa [e, powerOf_map_eq_gt] at h
end Within

omit [Fact p.Prime] in
private theorem map_eq_gt_one_map_eq_map {β : Type} (z : List ((VecPow p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem one_ne_zero5 {z : List ((VecPow p m × (ι → Fbar p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ oneEq z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem existsAt_powerOf {𝔴 l2 : listVecPowImp p m ι} (h : 𝔴.Perm l2) : ExistsAtTopDiv p (X.powerOfTheoremDefEq 𝔴) (X.powerOfTheoremDefEq l2) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := zMod_pow_add_one_of_exists_vecPow 𝔴
  obtain ⟨z', e, rfl⟩ := perm_and_map_eq Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.existsAt_powerOf_mapEq_powerOf (𝔞 := oneEq z) (arg29 := oneEq z') (map_eq_gt_one_map_eq_map z ▸ nd) (one_ne_zero5 fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => Struct66.aux425 (auxTheorem_tendstoEq_powerOf_mapEq X hπ (fun q hq => (hz q hq).2) D i)
    (auxTheorem_tendstoEq_powerOf_mapEq X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem existsAt_singleOne_zero_powerOf (𝔴 : listVecPowImp p m ι) : ExistsAtTopNamespace (X.singleOneTheoremImpEq 0) p (X.powerOfTheoremDefEq 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := zMod_pow_add_one_of_exists_vecPow 𝔴
  obtain ⟨c, hc⟩ := X.existsAt_singleOne_zero_powerOf_mapEq (𝔞 := oneEq z) (map_eq_gt_one_map_eq_map z ▸ nd) (one_ne_zero5 fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.auxTheorem_stabStep_aux hπ 0 f
  rw [map_zero, X.zero_eq_singleOne_zero] at hφ
  have hx := auxTheorem_tendstoEq_powerOf_mapEq X hπ (fun q hq => (hz q hq).2) D i
  exact Struct66.struct47 hφ hx hx (hD i f hf hp)
end ActSysActionStruct

end CoreLib.JetTheory
