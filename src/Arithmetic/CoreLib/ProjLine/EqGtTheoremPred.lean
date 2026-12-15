module

public import Arithmetic.CoreLib.ProjLine.Data
import Arithmetic.CoreLib.ProjLine.AddOnePullbackEqAdd2
import Arithmetic.CoreLib.ProjLine.MapMulMatrixELe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

namespace Data2
variable {k : ℕ} (D : Data2 M k)

private theorem monotone_eq_gt_step (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem eq_iInf_eq_gt_step_sub (e : ℕ) :
    D.fn138 e = ⨅ v, NSAddOneAdd.fn144 (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem mul_eqAdd_eq_sum : 2 * D.eq_add = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem eq_iInf_boxProd_pullback (e : ℕ) : D.fn138 e = ⨅ v, (boxProdFinMulEqGt (D.z v) (D.R v)).pullback (truncMulInv (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => NSAddOneAdd.eq_pullback_truncMul (D.det v) (D.monotone_eq_gt_step v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem mapEq6 : fn2.MapEqAddLe D.fn138 := fun α β e => le_iInf fun v =>
  (LatticeSystem.Sub.map_le_map2 _ (iInf_le _ v)).trans (NSAddOneAdd.mapEq5 (D.det v) (D.monotone_eq_gt_step v) α β e)

theorem add_one_pullback_eqAdd2 {α β : K} (h : D.Pred49 (β, -α)) (e : ℕ) : (D.fn138 (e + 1)).pullback (eqAddOne α β e) = D.fn138 e := by
  rw [eq_iInf_eq_gt_step_sub, eq_iInf_eq_gt_step_sub, FinSystem.iInf_pullback_sub_eq]
  exact iInf_congr fun v => NSAddOneAdd.add_one_pullback_eqAdd3 (D.det v) (D.monotone_eq_gt_step v)
    (by simpa [mulSum, sub_eq_add_neg] using h.2 v) e

private theorem add_one_pullback_eqAdd_sub_one_eq {p : K × K} (hp : D.Pred49 p) (e : ℕ) :
    (D.fn138 (e + 1)).pullback (eqAddOne p.2 (-p.1) e) = D.fn138 e := by
  have h := D.add_one_pullback_eqAdd2 (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : eqAddOne p.2 (-p.1) e = (-1 : K) • eqAddOne (-p.2) p.1 e := by
    ext i j
    simp only [eqAddOne, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, LatticeSystem.Sub.pullback_smul_eq_pullback isUnit_one.neg, h]

private theorem natDegree_le_mul_eqAdd : D.mul11.natDegree ≤ 2 * D.eq_add := by
  rw [mul_eqAdd_eq_sum]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => NSBinaryMonomialsMul.linFactor_pow_natDegree_le _ _ _)

private theorem pullback_eq_tov747052_mulMatrix_mul_add_mul (e : ℕ) : LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (mulMatrix D.mul11 e (e + 2 * D.eq_add)) ⊥ = ⊥ :=
  pullback_eq_tov747052_mulMatrix (NSDegNatDegree.prod_linFactor_zero_pow _ D.det) e _ D.natDegree_le_mul_eqAdd

private theorem map_eq_tov747052_truncMul (e : ℕ) :
    LatticeSystem.Sub.map (M := M.toLatticeSystem) (NSDegNatDegree.truncMulOneAbbrev D.g (fun v => 2 * D.R v) (e + 2 * D.eq_add)) ⊤ = ⊤ ∧
      LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (NSDegNatDegree.truncMulOneAbbrev D.g (fun v => 2 * D.R v) (e + 2 * D.eq_add)) ⊥ =
        LatticeSystem.Sub.map (mulMatrix D.mul11 e (e + 2 * D.eq_add)) ⊤ := by
  rw [mul_eqAdd_eq_sum]
  exact matrix_fin_add_sum D.g D.det D.field16 (fun v => 2 * D.R v) e

private theorem eq517 (e : ℕ) : D.fn138 e = (NSDegNatDegree.iInfEqGtTheoremSub (fun v => 2 * D.R v) fun v =>
    boxProdFinMulEqGt (D.z v) (D.R v)).pullback (NSDegNatDegree.truncMulOneAbbrev D.g (fun v => 2 * D.R v) e) := by
  rw [NSDegNatDegree.iInf_pullback_truncMul_eq, eq_iInf_boxProd_pullback]

theorem map_eq_tov747052_mulMatrix (e : ℕ) :
    LatticeSystem.Sub.map (M := M.toLatticeSystem) (mulMatrix D.mul11 e (e + 2 * D.eq_add)) ⊤ ≤ D.fn138 (e + 2 * D.eq_add) := by
  rw [← (D.map_eq_tov747052_truncMul e).2, eq517]
  exact LatticeSystem.Sub.aux293 _ bot_le

private theorem add_mul_eqAdd_pullback (e : ℕ) : (D.fn138 (e + 2 * D.eq_add)).pullback (mulMatrix D.mul11 e (e + 2 * D.eq_add)) = ⊤ :=
  top_unique (LatticeSystem.Sub.map_le_iff_le_pullback.1 (D.map_eq_tov747052_mulMatrix e))

private theorem zero_eq5 (p : K × K) (A : M.Sub (Fin 0)) : A.map (binaryMonomials p 0) = ⊥ := by
  rw [LatticeSystem.Sub.eq250 A ⊥, LatticeSystem.Sub.bot_sub_map_eq]

theorem dimOf_eq_eq {p : K × K} (hp : D.Pred49 p) (e : ℕ) :
    FinSystem.dimOf (M := M) ((D.fn138 e).map (binaryMonomials p e)) = D.fn258 e := by
  rcases e with _ | e
  · rw [zero_eq5, FinSystem.dimOf_bot_sub_eq, fn258, sub_self]
  · rw [fn258, NSAbsOneZero.dimOf_eq_dimOf_eq_map_binaryMonomials_add hp.1 (D.fn138 (e + 1)), D.add_one_pullback_eqAdd_sub_one_eq hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem monotone_eq_gt_map_binaryMonomials {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.fn138 e).map (binaryMonomials p e) :=
  NSAbsOneZero.eq109 D.mapEq6 hp

private theorem dimOf_add_mul_eqAdd_eq_mul_totalOf (e : ℕ) :
    FinSystem.dimOf (D.fn138 (e + 2 * D.eq_add)) = e * M.totalOf + ∑ v, ((D.z v).average + D.R v * M.totalOf) := by
  obtain ⟨field49, ker⟩ := D.map_eq_tov747052_truncMul e
  rw [NSDegNatDegree.dimOf_eq_dimOf_eq_map_add_dimOf (D.pullback_eq_tov747052_mulMatrix_mul_add_mul e) ker, add_mul_eqAdd_pullback, eq517, LatticeSystem.Sub.pullback_map_eq, field49,
    top_inf_eq, NSDegNatDegree.dimOf_iInf_eq_sum2, FinSystem.dimOf_top_sub_eq, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).average_eq2, boxProdFinMulEqGt, dimOf_boxProd_eq_sum_dimOf, Finset.sum_range]

private theorem eq_totalOf {e : ℕ} (he : 2 * D.eq_add < e) : D.fn258 e = M.totalOf := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.eq_add := ⟨e - 1 - 2 * D.eq_add, by omega⟩
  rw [fn258, show d + 1 + 2 * D.eq_add - 1 = d + 2 * D.eq_add by omega, dimOf_add_mul_eqAdd_eq_mul_totalOf, dimOf_add_mul_eqAdd_eq_mul_totalOf]
  push_cast
  ring

theorem map_binaryMonomials_eq_top {p : K × K} (hp : D.Pred49 p) {e : ℕ} (he : 2 * D.eq_add < e) : (D.fn138 e).map (binaryMonomials p e) = ⊤ :=
  NSDegNatDegree.eq228 le_top ((D.dimOf_eq_eq hp e).trans (D.eq_totalOf he)).ge

theorem dimOf_add_mul_eqAdd (e : ℕ) :
    FinSystem.dimOf (D.fn138 (e + 2 * D.eq_add)) = e * M.totalOf + ∑ v, ((D.z v).average + D.R v * M.totalOf) := D.dimOf_add_mul_eqAdd_eq_mul_totalOf e

private theorem antitone4 : Antitone D.fn248 := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem eq287 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.fn248 s = D.fn248 a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [fn248, fn248, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem mul_eqAdd_lt_sub : 2 * D.eq_add < D.fn248 (-D.eq_add) := by
  rw [fn248, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem eqAdd_add_one_eq : D.fn248 (D.eq_add + 1) = 0 := by
  rw [fn248, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem antiAntitone_eq_gt3 (p : K × K) (hp : D.Pred49 p) : AntiAntitoneStep fun a => (D.fn138 (D.fn248 a)).map (binaryMonomials p _) := by
  refine AntiAntitoneStep.aux166 (fun a b h => D.monotone_eq_gt_map_binaryMonomials hp.1 (D.antitone4 h)) (fun a => ?_)
    ⟨_, D.map_binaryMonomials_eq_top hp D.mul_eqAdd_lt_sub⟩ ⟨D.eq_add + 1, by rw [eqAdd_add_one_eq, zero_eq5]⟩
  obtain ⟨ε, hε, h⟩ := D.eq287 a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def eq20 (p : K × K) : M.F := if hp : D.Pred49 p then (D.antiAntitone_eq_gt3 p hp).unit2 else 0
theorem step_eq_map_binaryMonomials {p : K × K} (hp : D.Pred49 p) (a : ℝ) : (D.eq20 p).step a = (D.fn138 (D.fn248 a)).map (binaryMonomials p _) := by
  simp [eq20, hp]

theorem addOne_eq2 (e : ℕ) : D.addOne e e = D.fn138 e := NSAddOneAdd.eq362 _
theorem addOne_le2 {e e' : ℕ} (h : e ≤ e') : D.addOne e e' ≤ D.fn138 e' := NSAddOneAdd.le200 D.mapEq6 h

private theorem addOne_map_binaryMonomials_eq {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.addOne e e').map (binaryMonomials p e') = (D.fn138 e).map (binaryMonomials p e) := NSAddOneAdd.map_binaryMonomials_eq_map hp h

private theorem addOne_le_addOne {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.addOne e E ≤ D.addOne e' E :=
  (NSAddOneAdd.e''_le_e'' h h').trans (NSAddOneAdd.le230 (D.addOne_le2 h) E)

variable [Infinite K]

private theorem aux194 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.Pred49 p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.mulSum v (pointOf s) ≠ 0 :=
    eventually_all.2 fun v => NSAbsOneZero.mul_pointOf_one_add fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (NSAbsOneZero.mul_pointOf_one_add h)).exists
  exact ⟨pointOf s, ⟨ne_zero34 s, hs⟩, hl⟩

private theorem pred32 : ∃ p, D.Pred49 p := (D.aux194 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem addOne_add_one_map {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.addOne e (e' + 1) ⊓ (D.fn138 e').map (eqAddOne α β e') = (D.addOne e e').map (eqAddOne α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (LatticeSystem.Sub.map_le_map2 _ (D.addOne_le2 he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.aux194 h
    refine NSAddOneAdd.add_one_add_map (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.mapEq6
      ⟨NSBinaryMonomialsMul.linFactor_natDegree_le_one _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (LatticeSystem.Sub.pullback · _) (eqAdd_eq_mulMatrix_mul p.2 (-p.1) d).symm).trans (D.add_one_pullback_eqAdd_sub_one_eq hp d)
  · rw [eqAdd_eq_mulMatrix_mul]
    exact NSAddOneAdd.map_mulMatrix_e''_le he (by have := NSDegNatDegree.natDegree_le_one α β; omega)

private theorem addOne_add_one_pullback_eqAdd_eq_addOne {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.addOne e (e' + 1)).pullback (eqAddOne α β e') ⊓ D.fn138 e' = D.addOne e e' := by
  have := congrArg (LatticeSystem.Sub.pullback (eqAddOne α β e')) (D.addOne_add_one_map h he)
  rwa [LatticeSystem.Sub.pullback_eq_pullback, LatticeSystem.Sub.map_pullback_eq2, LatticeSystem.Sub.map_pullback_eq2, NSAbsOneZero.pullback_eqAdd_bot_sub h, sup_bot_eq, sup_bot_eq] at this

private theorem addOne_add_one_pullback {p : K × K} (hp : D.Pred49 p) {e e' : ℕ} (he : e ≤ e') :
    (D.addOne e (e' + 1)).pullback (eqAddOne p.2 (-p.1) e') = D.addOne e e' := by
  rw [← D.addOne_add_one_pullback_eqAdd_eq_addOne (NSAbsOneZero.ne_zero29 hp.1) he, left_eq_inf, ← D.add_one_pullback_eqAdd_sub_one_eq hp]
  exact LatticeSystem.Sub.aux293 _ (D.addOne_le2 (he.trans e'.le_succ))

theorem dimOf_addOne_add_eq (e j : ℕ) : FinSystem.dimOf (D.addOne e (e + j)) = FinSystem.dimOf (D.fn138 e) + j * D.fn258 e := by
  obtain ⟨p, hp⟩ := D.pred32
  induction j with
  | zero => simpa using congrArg FinSystem.dimOf (D.addOne_eq2 e)
  | succ j ih =>
    rw [← add_assoc, NSAbsOneZero.dimOf_eq_dimOf_eq_map_binaryMonomials_add hp.1 (D.addOne e (e + j + 1)), D.addOne_add_one_pullback hp (Nat.le_add_right e j), ih,
      D.addOne_map_binaryMonomials_eq hp.1 (by omega), D.dimOf_eq_eq hp]
    push_cast
    ring

private theorem addOne_eq {e e' : ℕ} (he : 2 * D.eq_add < e) (h : e ≤ e') : D.addOne e e' = D.fn138 e' := by
  refine NSDegNatDegree.eq228 (D.addOne_le2 h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dimOf_addOne_add_eq, D.eq_totalOf he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.eq_add := ⟨e - 2 * D.eq_add, by omega⟩
  rw [add_right_comm, dimOf_add_mul_eqAdd, dimOf_add_mul_eqAdd]
  push_cast
  ring

omit [Infinite K] in
private theorem min_mul_eqAdd_add (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.eq_add + 1) ≤ e' + 2 * D.eq_add := by omega

theorem add_isSaturated (e : ℕ) : (D.add3 e).IsSaturated := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | x2
  · exact LatticeSystem.Sub.eq250 _ _
  have deg := D.natDegree_le_mul_eqAdd
  have lin := NSDegNatDegree.natDegree_le_one α β
  have comm : mulMatrix D.mul11 (e' + 1) (e' + 2 * D.eq_add + 1) * eqAddOne α β e' =
      eqAddOne α β (e' + 2 * D.eq_add) * mulMatrix D.mul11 e' (e' + 2 * D.eq_add) := by
    rw [eqAdd_eq_mulMatrix_mul, eqAdd_eq_mulMatrix_mul, NSDegNatDegree.mulMatrix_mul_mulMatrix_eq _ (by omega), NSDegNatDegree.mulMatrix_mul_mulMatrix_eq _ (by omega),
      mul_comm D.mul11]
  rw [add3, add3, add_right_comm e' 1, LatticeSystem.Sub.pullback_eq_pullback_mul, comm, ← LatticeSystem.Sub.pullback_eq_pullback_mul,
    ← D.addOne_add_one_pullback_eqAdd_eq_addOne h (D.min_mul_eqAdd_add e x2), LatticeSystem.Sub.pullback_eq_pullback, add_mul_eqAdd_pullback, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem monotone_add : Monotone D.add3 := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | x2
  · exact (LatticeSystem.Sub.eq250 _ _).le
  · exact LatticeSystem.Sub.aux293 _ (D.addOne_le_addOne (min_le_min_right _ h) (D.min_mul_eqAdd_add e₂ x2))

set_option linter.unusedSectionVars false in
theorem add_zero_eq_bot (e' : ℕ) : D.add3 0 e' = ⊥ := by
  have bot : D.addOne 0 (e' + 2 * D.eq_add) = ⊥ :=
    (congrArg (NSAddOneAdd.fn46 · _) (LatticeSystem.Sub.eq250 (D.fn138 0) ⊥)).trans (NSAddOneAdd.bot_sub_fin_eq _ _)
  rw [add3, Nat.zero_min, bot, pullback_eq_tov747052_mulMatrix_mul_add_mul]

theorem add_eq_top {e : ℕ} (he : 2 * D.eq_add < e) (e' : ℕ) : D.add3 e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | x2
  · exact LatticeSystem.Sub.eq250 _ _
  · rw [add3, D.addOne_eq (by omega) (D.min_mul_eqAdd_add e x2), add_mul_eqAdd_pullback]

theorem addOne_le_add {e e' : ℕ} (h : e ≤ e') : D.addOne e e' ≤ D.add3 e e' := by
  rcases lt_or_ge (2 * D.eq_add) e with he | he
  · exact le_top.trans_eq (D.add_eq_top he e').symm
  · rw [add3, min_eq_left (he.trans (Nat.le_succ _))]
    exact LatticeSystem.Sub.map_le_iff_le_pullback.1 (NSAddOneAdd.map_mulMatrix_e''_le h (by have := D.natDegree_le_mul_eqAdd; omega))

theorem le_add16 {e e' : ℕ} (h : e' ≤ e) : D.fn138 e' ≤ D.add3 e e' :=
  (D.addOne_eq2 e').ge.trans ((D.addOne_le_add le_rfl).trans (D.monotone_add h e'))

omit [Infinite K] in
private theorem mul_eqAdd_mul_ne {p : K × K} (hp : D.Pred49 p) : NSBinaryMonomialsMul.val p (2 * D.eq_add) D.mul11 ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), NSBinaryMonomialsMul.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, linFactor (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [NSBinaryMonomialsMul.eq_sum_fin_add]
    | insert v s fn94 ih =>
      rw [Finset.sum_insert fn94, Finset.prod_insert fn94, NSBinaryMonomialsMul.mul_eq_mul5 p (NSBinaryMonomialsMul.linFactor_pow_natDegree_le _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => NSBinaryMonomialsMul.linFactor_pow_natDegree_le _ _ _)),
        NSBinaryMonomialsMul.linFactor_pow_eq_zero]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [mul_eqAdd_eq_sum]
  exact prod _

omit [Infinite K] in
private theorem add_map_binaryMonomials_le {p : K × K} (hp : D.Pred49 p) (e e' : ℕ) :
    (D.add3 e e').map (binaryMonomials p e') ≤ (D.fn138 e).map (binaryMonomials p e) := by
  rcases eq_or_ne e' 0 with rfl | x2
  · exact (zero_eq5 p _).trans_le bot_le
  rw [← LatticeSystem.Sub.map_smul_eq_map2 (D.mul_eqAdd_mul_ne hp).isUnit, ← NSAddOneAdd.binaryMonomials_mul_mulMatrix_eq_smul p D.natDegree_le_mul_eqAdd rfl,
    ← LatticeSystem.Sub.map_eq_map_mul]
  refine (LatticeSystem.Sub.map_le_map2 _ (LatticeSystem.Sub.pullback_map_le _ _)).trans ?_
  rw [D.addOne_map_binaryMonomials_eq hp.1 (D.min_mul_eqAdd_add e x2)]
  exact D.monotone_eq_gt_map_binaryMonomials hp.1 (min_le_left _ _)

private theorem add_map_binaryMonomials_eq {p : K × K} (hp : D.Pred49 p) (e : ℕ) :
    (D.add3 e e).map (binaryMonomials p e) = (D.fn138 e).map (binaryMonomials p e) :=
  (D.add_map_binaryMonomials_le hp e e).antisymm (LatticeSystem.Sub.map_le_map2 _ (D.le_add16 le_rfl))

def theoremPredEq (e : ℕ) : SatIsSaturatedNamespace M := ⟨D.add3 e, D.add_isSaturated e⟩

private theorem theoremPred_eq_map_binaryMonomials (e : ℕ) {p : K × K} (hp : D.Pred49 p) : (D.theoremPredEq e).eq20 p = (D.fn138 e).map (binaryMonomials p e) :=
  le_antisymm (iSup_le (D.add_map_binaryMonomials_le hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.add_map_binaryMonomials_eq hp e).ge)

theorem theoremPred_eq (e : ℕ) : (D.theoremPredEq e).fn262 = D.fn258 e := by
  obtain ⟨p, hp⟩ := D.pred32
  rw [← SatIsSaturatedNamespace.dimOf_eq3 _ hp.1, D.theoremPred_eq_map_binaryMonomials e hp, D.dimOf_eq_eq hp]

theorem theoremPred_bddAbove (e : ℕ) : (D.theoremPredEq e).BddAboveRangeEq := by
  refine ⟨e * D.fn258 e - FinSystem.dimOf (D.fn138 e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.theoremPredEq e).monotone_eq_gt_mul (Nat.le_add_left j e)).trans ?_
  have low : FinSystem.dimOf (D.addOne e (e + j)) ≤ FinSystem.dimOf ((D.theoremPredEq e).b (e + j)) :=
    FinSystem.dimOf_le_dimOf2 (D.addOne_le_add (Nat.le_add_right e j))
  rw [dimOf_addOne_add_eq] at low
  simp only [theoremPred_eq, Nat.cast_add]
  linarith

theorem theoremPred_eq_add_map (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.theoremPredEq e).eq20 p = (D.add3 e e).map (binaryMonomials p e) := by
  refine (NSDegNatDegree.eq228 (le_iSup (α := M.Sub Unit) (fun e' => ((D.theoremPredEq e).b e').map (binaryMonomials p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.pred32
  rw [show (⨆ e', _) = (D.theoremPredEq e).eq20 p from rfl, SatIsSaturatedNamespace.dimOf_eq3 _ hp, theoremPred_eq, ← D.dimOf_eq_eq hp', ← D.add_map_binaryMonomials_eq hp']
  rcases e with _ | e
  · rw [zero_eq5, zero_eq5]
  · exact ((D.theoremPredEq _).dimOf_eq_add_one_map_binaryMonomials_add hp'.1 e).trans ((D.theoremPredEq _).dimOf_eq_add_one_map_binaryMonomials_add hp e).symm

theorem theoremPred_eq_map_binaryMonomials2 (e : ℕ) {p : K × K} (hp : D.Pred49 p) : (D.theoremPredEq e).eq20 p = (D.fn138 e).map (binaryMonomials p e) :=
  D.theoremPred_eq_map_binaryMonomials e hp

private theorem addOne_add_pullback_mulMatrix {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.Pred49 (subZeroOne g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.addOne e (e' + q)).pullback (mulMatrix (linFactor g 0 ^ q) e' (e' + q)) = D.addOne e e' := by
  induction q with
  | zero => exact (congrArg (LatticeSystem.Sub.pullback · _) (NSDegNatDegree.mulMatrix_one_eq_one e')).trans (LatticeSystem.Sub.pullback_one_matrix_eq _)
  | succ q ih =>
    have step := D.addOne_add_one_pullback hoff (he.trans (Nat.le_add_right e' q))
    rw [subZeroOne, neg_neg, eqAdd_eq_mulMatrix_mul] at step
    rw [pow_succ', ← NSDegNatDegree.mulMatrix_mul_mulMatrix_eq _ (e' := e' + q) (by have := NSBinaryMonomialsMul.linFactor_pow_natDegree_le g 0 q; omega),
      ← LatticeSystem.Sub.pullback_eq_pullback_mul, ← ih]
    exact congrArg _ step

theorem addOne_add_map_truncMul {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.Pred49 (subZeroOne g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.addOne e (e + j)).map (truncMulInv g q _) = (D.theoremPredEq e).fn125 g q := by
  refine NSDegNatDegree.eq228 ?_ (le_of_eq ?_)
  · refine (LatticeSystem.Sub.map_le_map2 _ (D.addOne_le_add (Nat.le_add_right e j))).trans ?_
    rw [NSDegNatDegree.map_truncMul_eq_pullback hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.theoremPredEq e).b n).pullback (linFactorZeroPow g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := NSDegNatDegree.dimOf_eq_dimOf_eq_map_add_dimOf (pullback_eq_tov747052_mulMatrix (pow_ne_zero q (NSBinaryMonomialsMul.linFactor_zero_ne_zero hg)) (e + i) q
      (NSBinaryMonomialsMul.linFactor_pow_natDegree_le g 0 q)) (NSAddOneAdd.pullback_truncMul_add_bot hg q (e + i)) (D.addOne e (e + i + q))
    rw [D.addOne_add_pullback_mulMatrix hoff (Nat.le_add_right e i), add_assoc, dimOf_addOne_add_eq, dimOf_addOne_add_eq, Nat.cast_add] at count
    rw [SatIsSaturatedNamespace.dimOf_eq_mul _ hg, theoremPred_eq]
    linarith

theorem theoremPred_le {e : ℕ} {𝔟 : SatIsSaturatedNamespace M} (h : D.fn138 e ≤ 𝔟.b e) : D.theoremPredEq e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.pred32
  have below : ∀ d ≤ e, D.fn138 d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.add_one_pullback_eqAdd_sub_one_eq hp, ← 𝔟.sat _ _ d (NSAbsOneZero.ne_zero29 hp.1)]
    exact LatticeSystem.Sub.aux293 _ ih) h hd
  refine SatIsSaturatedNamespace.le_iff_le7.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | x2
  · exact (LatticeSystem.Sub.eq250 _ _).le
  rw [← (NSDegNatDegree.degNat_prod_linFactor_zero 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.eq_add) (by rw [mul_eqAdd_eq_sum])]
  exact LatticeSystem.Sub.aux293 _ ((NSAddOneAdd.le230 (below _ (min_le_left _ _)) _).trans
    (NSAddOneAdd.le200 𝔟.sat.mul (D.min_mul_eqAdd_add e x2)))

set_option linter.unusedSectionVars false in
theorem struct_fin_add_and {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, LatticeSystem.Struct70 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    LatticeSystem.Struct70 𝒰 (Fin e') (D.add3 e e') ∧ LatticeSystem.Struct70 𝒰 (Fin e') (D.fn138 e') := by
  have word : ∀ n, LatticeSystem.Struct70 𝒰 (Fin n) (D.fn138 n) := fun n =>
    NSAddOneAdd.struct_iInf fun v => (NSAddOneAdd.struct_iInf fun j => (h v _).comap _).map _
  exact ⟨(NSAddOneAdd.struct_iSup_sub fun i => (word _).map _).comap _, word e'⟩

theorem range_eq_gt_theoremPred : (Set.range fun a => D.theoremPredEq (D.fn248 a)).Finite := by
  refine ((Set.finite_Iic (2 * D.eq_add + 1)).image D.theoremPredEq).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.fn248 a) (2 * D.eq_add + 1), Set.mem_Iic.2 (min_le_right _ _), SatIsSaturatedNamespace.ext (funext fun e' => ?_)⟩
  simp only [theoremPredEq, add3]
  rw [min_assoc, min_self]
theorem antitone_eq_gt_theoremPred : Antitone fun a => D.theoremPredEq (D.fn248 a) := fun _ _ h => D.monotone_add (D.antitone4 h)
theorem theoremPred_eq_theoremPred3 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.theoremPredEq (D.fn248 s) = D.theoremPredEq (D.fn248 a) :=
  (D.eq287 a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem theoremPred_eq_const_top2 : ∃ a, D.theoremPredEq (D.fn248 a) = SatIsSaturatedNamespace.const ⊤ :=
  ⟨-D.eq_add, SatIsSaturatedNamespace.ext (funext fun e => (D.add_eq_top D.mul_eqAdd_lt_sub e).trans (SatIsSaturatedNamespace.const_top_sub_unit e).symm)⟩
theorem theoremPred_eq_const_bot : ∃ a, D.theoremPredEq (D.fn248 a) = SatIsSaturatedNamespace.const ⊥ :=
  ⟨D.eq_add + 1, SatIsSaturatedNamespace.ext (funext fun e => (D.eqAdd_add_one_eq ▸ D.add_zero_eq_bot e).trans (SatIsSaturatedNamespace.const_bot_sub_unit e).symm)⟩
def eqGtTheoremPred : Struct21 M :=
  ⟨fun a => D.theoremPredEq (D.fn248 a), D.range_eq_gt_theoremPred, fun _ => D.theoremPred_bddAbove _, D.antitone_eq_gt_theoremPred, D.theoremPred_eq_theoremPred3, D.theoremPred_eq_const_top2, D.theoremPred_eq_const_bot⟩
abbrev h (D : Data2 M k) (h6 : M.totalOf = 1) : Struct21 M := D.eqGtTheoremPred
end Data2
end ProjLine
end CoreLib
