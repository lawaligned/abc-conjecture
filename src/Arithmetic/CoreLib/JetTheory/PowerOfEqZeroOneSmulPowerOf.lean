module

public import Arithmetic.CoreLib.JetTheory.ListVecPowImp
public import Arithmetic.CoreLib.JetTheory.DilatransvectionMonoLapplyOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP

section CommuteAuxDef
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def OneMapEndEq (N : Struct66 M) (e : carrierEqAbs (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.mapEnd (N.aux43 f)) = (e.1 S).mapEnd (N.aux43 f)

namespace OneMapEndEq
variable {N : Struct66 M} {e e' : carrierEqAbs (M.Sub Unit)}
theorem one_one : OneMapEndEq N 1 := fun _ _ => rfl
theorem mul (h : OneMapEndEq N e) (h' : OneMapEndEq N e') : OneMapEndEq N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).mapEnd _
  rw [h', h]
theorem aux5 {l : List (carrierEqAbs (M.Sub Unit))} (h : ∀ e ∈ l, OneMapEndEq N e) : OneMapEndEq N l.prod :=
  List.prod_induction _ (fun _ _ => mul) one_one h
theorem twistBy {u : (LabelledNetwork M)ˣ} (h : N.CommuteAuxDef u.1) : OneMapEndEq N (eqMapEndOne u) := fun f S => by
  change (S.mapEnd _).mapEnd u.1 = (S.mapEnd u.1).mapEnd _
  rw [← LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, ← LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, (h f).eq]
theorem struct (h : OneMapEndEq N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : Struct55 (N.aux43 f) x y c) :
    Struct55 (N.aux43 f) (e • x) (e • y) c := fun a => by
  rw [carrierEqAbs.smul_step_step, carrierEqAbs.smul_step_step, ← h]
  exact e.1.monotone (s a)
theorem mul_eqMap_tor_eq (h : OneMapEndEq N e) (p D : ℕ) (t : Kˣ) : e * eqMapEndOne (N.tor p D t) = eqMapEndOne (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end OneMapEndEq

theorem ExistsAtTopNamespace.existsAt_eq_gt_smul {N : Struct66 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : ExistsAtTopNamespace N p y) {e : ℕ → ι → carrierEqAbs (M.Sub Unit)}
    (he : ∀ D i, OneMapEndEq N (e D i)) : ExistsAtTopNamespace N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).struct (hD i f hf hp)⟩
end CommuteAuxDef

section Sec10
variable {p m : ℕ}
theorem eqEq_invFun2 {k : ℕ →₀ ℤ} {a : ℕ} {u : VecPow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    EqEqSupportedAbsEq (invFunEqSub a u) k k := eqEq_invFun (eq_zero_of_mem_supportedAbs.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem invFun_mul_invFun_zero {a : ℕ} (ha : a ≠ 0) {w : VecPow p m} (hw : w 0 = 0) (u : VecPow p m) :
    invFunEqSub a w * invFunEqSub 0 u = invFunEqSub 0 (u + u a • w.erase a) * invFunEqSub a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (invFunEqSub a w).1 ((invFunEqSub 0 u).1 v) = (invFunEqSub 0 _).1 ((invFunEqSub a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [invFun_one_eq_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem orAt2 (v : VecPow p m) : OrAtTopDef (fn287 v) := Or.inl (Submodule.fg_span_singleton v)
theorem pred_basisVec_vecPow (k : ℕ →₀ ℤ) (a : ℕ) : Pred35 k (fn287 (basisVec a : VecPow p m)) :=
  pred46 (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end Sec10

variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
theorem oneMap {g : fn85 p m} {N : Struct66 Ω} (h : X.theorem4 g N = N) : OneMapEndEq N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).mapEnd _
  rw [app_unit_mapEnd_eq, N.theoremHom_aux_eq_map (X.act.fintypeSub4 g)]
  exact congrArg (fun N' : Struct66 Ω => LatticeSystem.Sub.mapEnd (N'.aux43 f) _) h
theorem oneMap_toLp {k : ℕ →₀ ℤ} {a : ℕ} {u : VecPow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : Fbar p) :
    OneMapEndEq (X.toLpDefSingleOne k) (X.fn231 a u D t) := by
  unfold fn231
  split_ifs with ht
  · exact OneMapEndEq.one_one
  · have hc : (X.toLpDefSingleOne k).CommuteAuxDef ((X.singleOneTheoremImpEq a).tor p D (Units.mk0 t ht)).1 := X.toLp_commuteAux_toLp_aux _ _ _
    exact ((OneMapEndEq.twistBy hc.inv2).mul (X.oneMap (X.theorem_toLp_eq_toLp (eqEq_invFun2 h)))).mul (OneMapEndEq.twistBy hc)
theorem oneMap_toLp_defEq {k : ℕ →₀ ℤ} {𝔴 : listVecPowImp p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    OneMapEndEq (X.toLpDefSingleOne k) (X.defEqPowerOf 𝔴 D i) := by
  refine OneMapEndEq.aux5 fun e he => ?_
  simp only [listVecPowImp.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.oneMap_toLp (h x hx) D _
theorem eqMap_toLp_tor_smul (k : ℕ →₀ ℤ) (a D : ℕ) (t : (Fbar p)ˣ) :
    eqMapEndOne ((X.toLpDefSingleOne k).tor p D t) • X.ζ (fn287 (basisVec a)) = X.ζ (fn287 (basisVec a)) :=
  eqMap_smul_eq fun c => Struct66.stab_aux2 (X.toLp_pred (orAt2 _) (pred_basisVec_vecPow k a) c) _

theorem defEq_eq_zero_one (x : VecPow p m × (ι → Fbar p)) (𝔴 : listVecPowImp p m ι) (D : ℕ) (i : ι) :
    X.defEqPowerOf (x :: 𝔴) D i = X.fn231 0 x.1 D (x.2 i) * X.defEqPowerOf 𝔴 D i := by simp [defEqPowerOf, mapEqGtZeroOne, listVecPowImp.at]
theorem defEq_listVec_eq_one (D : ℕ) (i : ι) : X.defEqPowerOf ([] : listVecPowImp p m ι) D i = 1 := rfl
theorem powerOf_eq_defEq_smul (𝔴 : listVecPowImp p m ι) (D : ℕ) (i : ι) : X.powerOfTheoremDefEq 𝔴 D i = X.defEqPowerOf 𝔴 D i • X.ζ (fn287 (basisVec 0)) := rfl
theorem powerOf_eq_zero_one_smul_powerOf (x : VecPow p m × (ι → Fbar p)) (𝔴 : listVecPowImp p m ι) (D : ℕ) (i : ι) :
    X.powerOfTheoremDefEq (x :: 𝔴) D i = X.fn231 0 x.1 D (x.2 i) • X.powerOfTheoremDefEq 𝔴 D i := by rw [powerOf_eq_defEq_smul, defEq_eq_zero_one, mul_smul, powerOf_eq_defEq_smul]
theorem eqMap_singleOne_zero_tor (𝔴 : listVecPowImp p m ι) (r : ι → (Fbar p)ˣ) (D : ℕ) (i : ι) :
    eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (r i))⁻¹ * X.defEqPowerOf 𝔴 D i * eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (r i)) =
      X.defEqPowerOf (𝔴.map fun x => (x.1, (fun i => (r i : Fbar p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [defEq_listVec_eq_one]
  | cons x 𝔴 ih =>
    rw [List.map_cons, defEq_eq_zero_one, defEq_eq_zero_one, ← ih]
    simp only [Pi.mul_apply]
    rw [← eqMap_singleOne_tor_inv, map_inv]
    group
theorem invFun_basisVec_mul_zero {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : VecPow p m) (D : ℕ) (t : Fbar p) :
    X.a (invFunEqSub a (basisVec b)) * X.fn231 0 u D t = X.fn231 0 (u + u a • basisVec b) D t * X.a (invFunEqSub a (basisVec b)) := by
  unfold fn231
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : OneMapEndEq (X.singleOneTheoremImpEq 0) (X.a (invFunEqSub a (basisVec b))) := X.oneMap (X.theorem_toLp_eq_toLp (eqEq_invFun2 fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (invFunEqSub a (basisVec b))) (eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (Units.mk0 t ht))) := hc.mul_eqMap_tor_eq p D _
  have h₂ := congrArg X.a (invFun_mul_invFun_zero ha (w := basisVec b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem eq_zero_one_invFun {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → Fbar p) (𝔴 : listVecPowImp p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (invFunEqSub a (basisVec b))) • X.powerOfTheoremDefEq 𝔴 D i =
      X.powerOfTheoremDefEq (𝔴.flatMap fun x => [x, (x.1 a • basisVec b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, powerOf_listVec_eq_basisVec]
    split_ifs
    · exact one_smul _ _
    · rw [X.smul_eq_eqEq _ (orAt2 _), eqEq_eq_one, invFun_one_eq_add, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, powerOf_eq_zero_one_smul_powerOf, powerOf_eq_zero_one_smul_powerOf, powerOf_eq_zero_one_smul_powerOf, ← ih]
    by_cases hs : s i = 0
    · simp [hs, zero_eq_one6]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.invFun_basisVec_mul_zero ha hb hab, add_eq_mul2, mul_assoc]
end ActSysActionStruct

end CoreLib.JetTheory
