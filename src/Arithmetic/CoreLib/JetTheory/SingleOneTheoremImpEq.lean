module

public import Arithmetic.CoreLib.JetTheory.WittVectorImpLabelledNetwork
public import Arithmetic.CoreLib.JetTheory.ExistsAtTopNamespace
import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
import Arithmetic.CoreLib.JetTheory.AtTopOne
import Arithmetic.CoreLib.NSAbsOneMem.MemLp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP

section Modules
variable {p m : ℕ}
abbrev fn287 (v : VecPow p m) : Struct50 p m := Submodule.span _ {v}
def supportedAbsEq (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : Struct50 p m := Finsupp.supported _ _ {l | k l = c}
def EqEqSupportedAbsEq (g : fn85 p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, eqEq9 g (supportedAbsEq p m k c) = supportedAbsEq p m k' c
def Pred35 (k : ℕ →₀ ℤ) (N : Struct50 p m) : Prop := N = ⨆ c, N ⊓ supportedAbsEq p m k c
def addLapplySmulRight (a : ℕ) (u : VecPow p m) : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem addLapply_eq_add_smul (a : ℕ) (u v : VecPow p m) : addLapplySmulRight a u v = v + v a • u.erase a := rfl
theorem addLapply_sub_addLapply_eq (a : ℕ) (u v : VecPow p m) : addLapplySmulRight a (-u) (addLapplySmulRight a u v) = v := by simp [addLapply_eq_add_smul]
def invFunEqSub (a : ℕ) (u : VecPow p m) : fn85 p m :=
  ⟨{ addLapplySmulRight a u with
      invFun := addLapplySmulRight a (-u), left_inv := addLapply_sub_addLapply_eq a u, right_inv := fun v => by simpa using addLapply_sub_addLapply_eq a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change addLapplySmulRight a u _ = _
      simp [addLapply_eq_add_smul, Finsupp.single_eq_of_ne hl.ne]⟩
theorem invFun_one_eq_add (a : ℕ) (u v : VecPow p m) : (invFunEqSub a u).1 v = v + v a • u.erase a := rfl
theorem invFun_add_eq_invFun (a : ℕ) (u u' : VecPow p m) : invFunEqSub a (u + u') = invFunEqSub a u * invFunEqSub a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (invFunEqSub a u).1 ((invFunEqSub a u').1 v)
  simp only [invFun_one_eq_add, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem invFun_zero_vecPow_eq (a : ℕ) : invFunEqSub a (0 : VecPow p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [invFun_one_eq_add])
theorem mem_one_iff_eq_zero {a : ℕ} {v : VecPow p m} : v ∈ hyp (1 : fn85 p m) a ↔ v a = 0 := NSAbsEqI.mem_one_iff_eq
def subLsingleComp (a : ℕ) : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def field27 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : Struct50 p m := fn287 (p ^ i • (basisVec a + s • basisVec b)) ⊔ fn287 (p ^ (i + 1) • basisVec b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
def a : fn85 p m →* carrierEqAbs (Ω.Sub Unit) := eqAppUnit X.act
theorem smul_eq_eqEq (g : fn85 p m) {N : Struct50 p m} (h : OrAtTopDef N) : X.a g • X.ζ N = X.ζ (eqEq9 g N) := X.field157 g N h
def theorem4 (g : fn85 p m) (N : Struct66 Ω) : Struct66 Ω := N.map (X.act.fintypeSub4 g)
theorem mul_eqMap_tor_eq_eqMap_theorem_tor (g : fn85 p m) (N : Struct66 Ω) (D : ℕ) (t : (Fbar p)ˣ) :
    X.a g * eqMapEndOne (N.tor p D t) = eqMapEndOne ((X.theorem4 g N).tor p D t) * X.a g := by
  rw [a, eqApp_mul_eqMap_eq, N.map_theoremHom_toMonoidHom_tor (X.act.fintypeSub4 g)]; rfl
theorem existsAt_theorem_eq_gt {g : fn85 p m} {N : Struct66 Ω} {y : ℕ → ι → Ω.F} (h : ExistsAtTopNamespace N p y) :
    ExistsAtTopNamespace (X.theorem4 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (Struct66.Pred55.map_pred_unitTheorem_iff (X.act.fintypeSub4 g)).2 (hD i)

theorem opposite5 {A A' : Struct50 p m} (hA : A.FG) (hA' : AtTopBasisVecMem A') (h : IsCompl A A') : RFiltration.Opposite (X.ζ A) (X.ζ A') :=
  X.field133.toMassTotalOfEq.opposite2 (.inl hA) (.inr hA') h
def aux34 {A A' : Struct50 p m} (hA : A.FG) (hA' : AtTopBasisVecMem A') (h : IsCompl A A') : Struct66 Ω := ⟨_, _, X.opposite5 hA hA' h⟩
theorem aux_pred {A A' N : Struct50 p m} (hA : A.FG) (hA' : AtTopBasisVecMem A') (h : IsCompl A A') (hN : OrAtTopDef N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.aux34 hA hA' h).Pred64 (X.ζ N) := X.field133.toMassTotalOfEq.pred5 hA hA' h hN e
theorem eq471 {N N' : Struct50 p m} (h : OrAtTopDef N) (h' : OrAtTopDef N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.field133.toMassTotalOfEq.eq224 h h' d).symm
private theorem lawOn_eq_lawOn6 {a : ℕ} {v w : VecPow p m} (fn94 : v a = 1) (hw : w a = 1) :
    (X.ζ (fn287 v)).lawOn = (X.ζ (fn287 w)).lawOn := by
  have opposite2 := fun {v : VecPow p m} (h : v a = 1) =>
    X.opposite5 (Submodule.fg_span_singleton v) (NSAbsEqI.atTop_one a) (NSAbsEqI.isCompl_span h)
  rw [(opposite2 fn94).symm.lawOn, (opposite2 hw).symm.lawOn]
theorem lawOn_eq_basisVec_zero {a : ℕ} {v : VecPow p m} (h : v a = 1) : (X.ζ (fn287 v)).lawOn = (X.ζ (fn287 (basisVec 0))).lawOn := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.lawOn_eq_lawOn6 h (by simp)
  · exact (X.lawOn_eq_lawOn6 (w := basisVec 0 + basisVec a) h (by simp [ne])).trans (X.lawOn_eq_lawOn6 (a := 0) (by simp [ne]) (by simp))
theorem basisVec_zero_lawOn_eq (c : ℝ) : (X.ζ (fn287 (basisVec 0))).lawOn {c} = 0 := by
  have fg : (fn287 (basisVec 0 : VecPow p m)).FG := Submodule.fg_span_singleton _
  refine X.field133.eq49 (.inl fg) (fun h0 => ?_) c
  have len : logbRelIndexToAddSubgroup (fn287 (basisVec 0 : VecPow p m)) ⊥ = (m + 1 : ℕ) := by
    rw [fn287, ← addMul_add_one_eq]
    exact logbRel_addMul_bot_eq (existsAbs_absEq 1 0) le_rfl
  have sq := X.field133.toMassTotalOfEq.nrm_pow_eq_mul_logbRel_bot fg
  rw [h0, len, nrm_zero_eq_zero, zero_pow two_ne_zero] at sq
  exact (mul_pos X.field133.pos (by positivity)).ne sq

theorem aux489 : ∃ C : MeasureFinIsFiniteMeasure (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (fn287 (basisVec l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.field133.toMassTotalOfEq.struct_eq_gt_span 1).aux489.imp fun _ h => h.1
def C : MeasureFinIsFiniteMeasure (ℕ → ℝ) (Ω.Sub Unit) := X.aux489.choose
def _root_.CoreLib.JetTheory.mulSum (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_abs_le_eq (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (fn287 (basisVec l))).step c :=
  (X.aux489.choose_spec l c).1
private theorem cell_abs_le_sub (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.aux489.choose_spec l c).2
private theorem mulSum_zero_zero : mulSum 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem mulSum_single_one_eq (a : ℕ) : mulSum (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [mulSum]
private theorem mulSum_add_eq_mulSum (k k' : ℕ →₀ ℤ) : mulSum (k + k') = mulSum k + mulSum k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem mulSum_smul_eq_gt (c : ℤ) (k : ℕ →₀ ℤ) : mulSum (c • k) = fun x => c * mulSum k x := by
  funext x
  rw [mulSum, Finsupp.sum_smul_index' (by simp), mulSum, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem mulSum_sub_eq_sub (k : ℕ →₀ ℤ) : mulSum (-k) = -mulSum k := by
  funext x
  simpa using congrFun (mulSum_smul_eq_gt (-1) k) x
theorem measurableMem_mulSum (k : ℕ →₀ ℤ) : MeasurableMemMemLp X.C (mulSum k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (NSAbsOneMem.memLp6 X.C (measurable_pi_apply l) (X.cell_abs_le_eq l)).const_mul _⟩
def toLpDefSingleOne (k : ℕ →₀ ℤ) : Struct66 Ω := toLpSubToLp (X.measurableMem_mulSum k)
def singleOneTheoremImpEq (a : ℕ) : Struct66 Ω := X.toLpDefSingleOne (Finsupp.single a 1)
private theorem toLp_eq_toLp {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : mulSum k = f) (hf : MeasurableMemMemLp X.C f) : X.toLpDefSingleOne k = toLpSubToLp hf := by
  subst e
  rfl
private theorem singleOne_eq_aux_fg_span_singleton (a : ℕ) :
    X.singleOneTheoremImpEq a = X.aux34 (Submodule.fg_span_singleton (basisVec a)) (NSAbsEqI.atTop_one a) (NSAbsEqI.isCompl_span (by simp)) :=
  (X.toLp_eq_toLp (mulSum_single_one_eq a) (mulSum_single_one_eq a ▸ X.measurableMem_mulSum _)).trans (toLp_eq _ (X.cell_abs_le_eq a) (X.cell_abs_le_sub a))
private theorem toLp_add_eq_toLp_and_toLp_add (k k' : ℕ →₀ ℤ) :
    (X.toLpDefSingleOne (k + k')).up = (X.toLpDefSingleOne k).up ⊞₂ (X.toLpDefSingleOne k').up ∧ (X.toLpDefSingleOne (k + k')).field98 = (X.toLpDefSingleOne k).field98 ⊞₂ (X.toLpDefSingleOne k').field98 := by
  rw [X.toLp_eq_toLp (mulSum_add_eq_mulSum k k') ((X.measurableMem_mulSum k).add (X.measurableMem_mulSum k'))]
  have e := (X.measurableMem_mulSum k).mem.toLp_add (X.measurableMem_mulSum k').mem
  exact ⟨(congrArg X.C.fn162 e).trans (X.C.add_eq18 _ _),
    (congrArg (fun f => X.C.fn162 (-f)) e).trans ((congrArg X.C.fn162 (neg_add _ _)).trans (X.C.add_eq18 _ _))⟩
private theorem toLp_zero_eq_zero_and_toLp_zero : (X.toLpDefSingleOne 0).up = 0 ∧ (X.toLpDefSingleOne 0).field98 = 0 := by
  rw [X.toLp_eq_toLp mulSum_zero_zero ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.zero_zero2, (congrArg X.C.fn162 neg_zero).trans X.C.zero_zero2⟩
theorem singleOne_eq_basisVec (a : ℕ) : (X.singleOneTheoremImpEq a).up = X.ζ (fn287 (basisVec a)) := congrArg Struct66.up (X.singleOne_eq_aux_fg_span_singleton a)
theorem singleOne_field_eq_one (a : ℕ) : (X.singleOneTheoremImpEq a).field98 = X.ζ (hyp 1 a) := congrArg Struct66.field98 (X.singleOne_eq_aux_fg_span_singleton a)
private theorem toLp_eq_and_toLp (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.toLpDefSingleOne k).up = X.ζ (NSAbsEqI.co p m s) ∧ (X.toLpDefSingleOne k).field98 = X.ζ (NSAbsEqI.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [NSAbsEqI.co, X.field133.bot, X.field133.top] using X.toLp_zero_eq_zero_and_toLp_zero
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, field98⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.toLp_add_eq_toLp_and_toLp_add _ _).1, (X.toLp_add_eq_toLp_and_toLp_add _ _).2, up, field98, ← singleOneTheoremImpEq, singleOne_eq_basisVec, singleOne_field_eq_one, fn287, NSAbsEqI.span_basisVec_vecPow_eq, NSAbsEqI.one_eq5,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [NSAbsEqI.co, NSAbsEqI.co, NSAbsEqI.co, Finsupp.supported_union]
      exact X.field133.toMassTotalOfEq.eq224 (.inl (by simpa using NSAbsEqI.aux195 {a})) (.inl (NSAbsEqI.aux195 s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [NSAbsEqI.co, NSAbsEqI.co, NSAbsEqI.co, Finsupp.supported_inter]
      exact X.field133.toMassTotalOfEq.eq360 (.inr (NSAbsEqI.atTop3 (by simp))) (.inr (NSAbsEqI.atTop3 (by simp)))
        ((NSAbsEqI.isCompl2 {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem toLp_eq_supportedAbs_one (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.toLpDefSingleOne k).up = X.ζ (supportedAbsEq p m k 1) ∧ (X.toLpDefSingleOne k).field98 = X.ζ (supportedAbsEq p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [supportedAbsEq, supportedAbsEq, one, zero]
  exact X.toLp_eq_and_toLp s hk
theorem zero_eq_singleOne_zero : X.fn261 0 = X.singleOneTheoremImpEq 0 := Struct66.ext (by simp [singleOne_eq_basisVec, fn261]) (X.singleOne_field_eq_one 0).symm
theorem toLp_sub_eq_toLp_sub (k : ℕ →₀ ℤ) : X.toLpDefSingleOne (-k) = (X.toLpDefSingleOne k).sub6 := by
  rw [X.toLp_eq_toLp (mulSum_sub_eq_sub k) ⟨(X.measurableMem_mulSum k).field91.neg, (X.measurableMem_mulSum k).mem.neg⟩]
  have e := (X.measurableMem_mulSum k).mem.toLp_neg
  exact Struct66.ext (congrArg X.C.fn162 e) ((congrArg (fun f => X.C.fn162 (-f)) e).trans (congrArg X.C.fn162 (neg_neg _)))
theorem toLp_pred_toLp_and (k k' : ℕ →₀ ℤ) : (X.toLpDefSingleOne k).Pred64 (X.toLpDefSingleOne k').up ∧ (X.toLpDefSingleOne k).Pred64 (X.toLpDefSingleOne k').field98 :=
  ⟨X.C.pred_sub2 _ _, X.C.pred_sub2 _ _⟩
private theorem abs_eq_and_atTop (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((NSAbsEqI.co p m {l | k l = c}).FG ∧ AtTopBasisVecMem (NSAbsEqI.co p m {l | k l = c}ᶜ)) ∧
    (X.toLpDefSingleOne (NSAbsEqI.indic k c)).up = X.ζ (NSAbsEqI.co p m {l | k l = c}) ∧
      (X.toLpDefSingleOne (NSAbsEqI.indic k c)).field98 = X.ζ (NSAbsEqI.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨NSAbsEqI.aux195 _, NSAbsEqI.atTop3 (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.toLp_eq_and_toLp _ fun l => by simp only [NSAbsEqI.indic_eq_one_zero k hc, mem]⟩
private def carrierEqAbsZero_mem'Eq (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.toLpDefSingleOne k).Pred64 z}
  zero_mem' := by
    change RFiltration.Pred64 _ _ z
    rw [X.toLp_zero_eq_zero_and_toLp_zero.1, X.toLp_zero_eq_zero_and_toLp_zero.2]
    exact fun a => by simp [RFiltration.Pred37]
  add_mem' {k k'} h h' := by
    change RFiltration.Pred64 _ _ z
    rw [(X.toLp_add_eq_toLp_and_toLp_add k k').1, (X.toLp_add_eq_toLp_and_toLp_add k k').2]
    exact (X.toLpDefSingleOne k').opposite2.pred70 (X.toLpDefSingleOne k).opposite2 (X.toLp_pred_toLp_and k' k).1 (X.toLp_pred_toLp_and k' k).2 h' h
  neg_mem' {k} h := by
    change (X.toLpDefSingleOne (-k)).Pred64 z
    rw [toLp_sub_eq_toLp_sub]
    exact RFiltration.Pred64.symm h
theorem toLp_pred {k : ℕ →₀ ℤ} {N : Struct50 p m} (h : OrAtTopDef N) (e : Pred35 k N) : (X.toLpDefSingleOne k).Pred64 (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • NSAbsEqI.indic k c ∈ X.carrierEqAbsZero_mem'Eq (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, field98⟩ := X.abs_eq_and_atTop k (Finsupp.mem_frange.1 hc).1
    change RFiltration.Pred64 _ _ _
    rw [up, field98]
    exact X.aux_pred fg cof (NSAbsEqI.isCompl2 _) h (NSAbsEqI.eq_abs_eq_abs e c)) c
  rwa [NSAbsEqI.sum_indic_eq_indic k subset_rfl] at mem
theorem toLp_commuteAux_toLp_aux (k k' : ℕ →₀ ℤ) (f : ℝ → Fbar p) : (X.toLpDefSingleOne k).CommuteAuxDef ((X.toLpDefSingleOne k').aux43 f) :=
  Struct66.commuteAux_aux (X.toLp_pred_toLp_and k k').1 (X.toLp_pred_toLp_and k k').2 f
private def carrierEqAbsOneEq (g : fn85 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.theorem4 g (X.toLpDefSingleOne q.1) = X.toLpDefSingleOne q.2}
  zero_mem' := Struct66.ext ((congrArg (X.act.unit2 g) X.toLp_zero_eq_zero_and_toLp_zero.1).trans ((X.act.unit_zero_eq_zero g).trans X.toLp_zero_eq_zero_and_toLp_zero.1.symm))
    ((congrArg (X.act.unit2 g) X.toLp_zero_eq_zero_and_toLp_zero.2).trans ((X.act.unit_zero_eq_zero g).trans X.toLp_zero_eq_zero_and_toLp_zero.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.theorem4 g N = N' → X.act.unit2 g N.up = N'.up := congrArg Struct66.up
    have field98 : ∀ {N N'}, X.theorem4 g N = N' → X.act.unit2 g N.field98 = N'.field98 := congrArg Struct66.field98
    refine Struct66.ext ?_ ?_
    · change X.act.unit2 g (X.toLpDefSingleOne (q.1 + q'.1)).up = (X.toLpDefSingleOne (q.2 + q'.2)).up
      rw [(X.toLp_add_eq_toLp_and_toLp_add _ _).1, (X.toLp_add_eq_toLp_and_toLp_add _ _).1, X.act.unit_eq_unit8, up h, up h']
    · change X.act.unit2 g (X.toLpDefSingleOne (q.1 + q'.1)).field98 = (X.toLpDefSingleOne (q.2 + q'.2)).field98
      rw [(X.toLp_add_eq_toLp_and_toLp_add _ _).2, (X.toLp_add_eq_toLp_and_toLp_add _ _).2, X.act.unit_eq_unit8, field98 h, field98 h']
  neg_mem' {q} h := by
    change X.theorem4 g (X.toLpDefSingleOne (-q.1)) = X.toLpDefSingleOne (-q.2)
    rw [toLp_sub_eq_toLp_sub, toLp_sub_eq_toLp_sub]
    exact congrArg Struct66.sub6 h
private theorem indic_mem_carrierEq {g : fn85 p m} {k k' : ℕ →₀ ℤ} (h : EqEqSupportedAbsEq g k k') (c : ℤ) :
    (NSAbsEqI.indic k c, NSAbsEqI.indic k' c) ∈ X.carrierEqAbsOneEq g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [NSAbsEqI.indic_zero_eq_zero, NSAbsEqI.indic_zero_eq_zero]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, field98⟩ := X.abs_eq_and_atTop k hc
  obtain ⟨-, up', h6⟩ := X.abs_eq_and_atTop k' hc
  have off : eqEq9 g (NSAbsEqI.co p m {l | k l = c}ᶜ) = NSAbsEqI.co p m {l | k' l = c}ᶜ := by
    rw [NSAbsEqI.abs_eq_iSup_div, NSAbsEqI.abs_eq_iSup_div, eqEq9, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine Struct66.ext ?_ ?_
  · change X.act.unit2 g (X.toLpDefSingleOne (NSAbsEqI.indic k c)).up = (X.toLpDefSingleOne (NSAbsEqI.indic k' c)).up
    rw [up, up', X.field157 g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.unit2 g (X.toLpDefSingleOne (NSAbsEqI.indic k c)).field98 = (X.toLpDefSingleOne (NSAbsEqI.indic k' c)).field98
    rw [field98, h6, X.field157 g _ (.inr cof), off]
theorem theorem_toLp_eq_toLp {g : fn85 p m} {k k' : ℕ →₀ ℤ} (h : EqEqSupportedAbsEq g k k') : X.theorem4 g (X.toLpDefSingleOne k) = X.toLpDefSingleOne k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (NSAbsEqI.indic k c, NSAbsEqI.indic k' c) ∈ X.carrierEqAbsOneEq g :=
    sum_mem fun c _ => zsmul_mem (X.indic_mem_carrierEq h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (NSAbsEqI.indic k c, NSAbsEqI.indic k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (NSAbsEqI.sum_indic_eq_indic k Finset.subset_union_left))
      (Prod.snd_sum.trans (NSAbsEqI.sum_indic_eq_indic k' Finset.subset_union_right))
  rwa [e] at mem
theorem theorem_eq_add_one {g : fn85 p m} (h : eqEq9 g (hyp 1 0) = hyp 1 0) {u : VecPow p m} (hu : g.1 (basisVec 0) = basisVec 0 + u.erase 0)
    (v : VecPow p m) : X.theorem4 g (X.fn261 v) = X.fn261 (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    mem_one_iff_eq_zero.1 (h.le (Submodule.mem_map_of_mem (mem_one_iff_eq_zero.2 Finsupp.erase_same)))
  have e : g.1 (basisVec 0 + v.erase 0) = basisVec 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine Struct66.ext ?_ ?_
  · refine (X.field157 g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [eqEq9, Submodule.map_span, Set.image_singleton]
    exact congrArg fn287 e
  · exact (X.field157 g _ (.inr (NSAbsEqI.atTop_one 0))).trans (congrArg X.ζ h)
theorem pred76 (v : VecPow p m) {N : Struct50 p m} (h : OrAtTopDef N) (hN : N ≤ hyp 1 0) : (X.fn261 v).Pred64 (X.ζ N) :=
  X.field133.toMassTotalOfEq.pred18 (Submodule.fg_span_singleton _) (NSAbsEqI.atTop_one 0) (NSAbsEqI.isCompl_span (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem existsAt_toLp_add (h : ExistsAtTopNamespace (X.toLpDefSingleOne k) p y) (h' : ExistsAtTopNamespace (X.toLpDefSingleOne k') p y) : ExistsAtTopNamespace (X.toLpDefSingleOne (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.toLp_eq_toLp (mulSum_add_eq_mulSum k k') ((X.measurableMem_mulSum k).add (X.measurableMem_mulSum k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => toLp_add_pred_add _ _ (hD.1 i) (hD.2 i)⟩
theorem existsAt_toLp_sub (h : ExistsAtTopNamespace (X.toLpDefSingleOne k) p y) : ExistsAtTopNamespace (X.toLpDefSingleOne (-k)) p y := X.toLp_sub_eq_toLp_sub k ▸ h.sub6
theorem existsAt_eq_gt_eqMap_toLp_add_tor (h : ExistsAtTopNamespace (X.toLpDefSingleOne k) p y) (h' : ExistsAtTopNamespace (X.toLpDefSingleOne k') p y) (t : ι → (Fbar p)ˣ) :
    ExistsAtTopDiv p (fun D i => eqMapEndOne ((X.toLpDefSingleOne (k + k')).tor p D (t i)) • y D i)
      fun D i => eqMapEndOne ((X.toLpDefSingleOne k).tor p D (t i) * (X.toLpDefSingleOne k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.toLp_eq_toLp (mulSum_add_eq_mulSum k k') ((X.measurableMem_mulSum k).add (X.measurableMem_mulSum k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    eqMap_toLp_add_tor _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem existsAt_toLp_unit_eq {y : Ω.F} (e : ℕ) (h : ExistsAtTopNamespace (X.toLpDefSingleOne ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    ExistsAtTopNamespace (X.toLpDefSingleOne k) p fun _ (_ : Unit) => y := by
  have h6 : mulSum ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * mulSum k x := by
    rw [mulSum_smul_eq_gt]
    norm_cast
  rw [X.toLp_eq_toLp h6 ((X.measurableMem_mulSum k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact toLp_pred_add_mul _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end ActSysActionStruct

end CoreLib.JetTheory
