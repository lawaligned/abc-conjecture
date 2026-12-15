module

public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange
import Arithmetic.CoreLib.Networks.IntegralAddAbsDirProj

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace CoreLib.Networks.NSAbcSetup
variable {A B C : Type}

structure MemMaxMem (pos : A → Plane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, dirProj θ (pos a) ≤ dirProj θ (pos (s θ))
  field91 : ∀ a, MeasurableSet {θ | s θ = a}

theorem memMax (pos : A → Plane) {T : Set A} (hT : T.Finite) (h6 : T.Nonempty) :
    ∃ s, MemMaxMem pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, dirProj θ (pos a) ≤ dirProj θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := h6
  clear h6
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have h8 : MeasurableSet {θ | ∀ a' ∈ T, dirProj θ (pos a') ≤ dirProj θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (NSAbsDirProj.continuous_eq_gt_dirProj _) (NSAbsDirProj.continuous_eq_gt_dirProj _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, dirProj θ (pos a') ≤ dirProj θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite h8 measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem MemMaxMem.eq_dirProj {pos : A → Plane} {T : Set A} {s : ℝ → A} (h : MemMaxMem pos T s) (hT : T.Finite) (θ : ℝ) :
    fn191 (pos '' T) θ = dirProj θ (pos (s θ)) :=
  le_antisymm (NSAbsDirProj.le206 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (NSAbsDirProj.dirProj_le (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → Plane) (impOption : A → Option C) (imp3 : C → B)

def absNodeEq (i : C) : Set A := {a | node a = imp3 i ∧ impOption a ≠ some i}

def Pair : Type := {j : C × A × A // impOption j.2.1 = some j.1 ∧ j.2.2 ∈ absNodeEq node impOption imp3 j.1}

variable {node impOption imp3}

namespace Pair
variable (j : Pair node impOption imp3)

def fn276 : C := j.1.1
def fn267 : A := j.1.2.1
def oneTheoremEq : A := j.1.2.2

theorem impOption_eq_some : impOption j.fn267 = some j.fn276 := j.2.1
theorem oneTheorem_mem_absNode_node : j.oneTheoremEq ∈ absNodeEq node impOption imp3 j.fn276 := j.2.2

theorem ext' {j j' : Pair node impOption imp3} (hk : j.fn267 = j'.fn267) (hx : j.fn276 = j'.fn276 → j.oneTheoremEq = j'.oneTheoremEq) : j = j' := by
  have hc : j.fn276 = j'.fn276 := Option.some.inj (j.impOption_eq_some.symm.trans (hk ▸ j'.impOption_eq_some))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem aux215 [Finite A] [Finite C] : Finite (Pair node impOption imp3) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def absNodeEqAndEq : Set ℝ := {θ | k (node j.fn267) θ = j.fn267 ∧ x j.fn276 θ = j.oneTheoremEq}

def fn183 : ℝ → ℝ := (j.absNodeEqAndEq k x).indicator fun θ => dirProj θ (pos j.fn267) - dirProj θ (pos j.oneTheoremEq)

def fn73 : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.fn183 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure EqSomeImp (node : A → B) (pos : A → Plane) (impOption : A → Option C) (imp3 : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  impOptionEqSomeImpNode : ∀ a i, impOption a = some i → node a = imp3 i
  top : ∀ b, MemMaxMem pos {a | node a = b} (k b)
  out : ∀ i, MemMaxMem pos (absNodeEq node impOption imp3 i) (x i)

namespace EqSomeImp
variable (h : EqSomeImp node pos impOption imp3 k x)
include h

theorem node_eq_imp (j : Pair node impOption imp3) : node j.fn267 = imp3 j.fn276 := h.impOptionEqSomeImpNode _ _ j.impOption_eq_some

theorem zero_le_pos (j : Pair node impOption imp3) (θ : ℝ) : 0 ≤ j.fn183 pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.fn267)).max θ j.oneTheoremEq (j.oneTheorem_mem_absNode_node.1.trans (h.node_eq_imp j).symm)
  rwa [hθ.1] at this

theorem intervalIntegrable_pos_volume_zero (j : Pair node impOption imp3) :
    IntervalIntegrable (j.fn183 pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.absNodeEqAndEq k x) := ((h.top _).field91 _).inter ((h.out _).field91 _)
  have hi : IntervalIntegrable (fun θ => dirProj θ (pos j.fn267) - dirProj θ (pos j.oneTheoremEq)) volume 0 (2 * Real.pi) :=
    ((NSAbsDirProj.continuous_eq_gt_dirProj _).fun_sub (NSAbsDirProj.continuous_eq_gt_dirProj _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem zero_le30 (j : Pair node impOption imp3) : 0 ≤ j.fn73 pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.zero_le_pos j θ) zero_le_two

def outMemTheorem {b : B} {θ : ℝ} {i : C} (hi : impOption (k b θ) = some i) : Pair node impOption imp3 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem outMem_pos_eq_dirProj {b : B} {θ : ℝ} {i : C} (hi : impOption (k b θ) = some i) :
    (h.outMemTheorem hi).fn183 pos k x θ = dirProj θ (pos (k b θ)) - dirProj θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.outMemTheorem hi).absNodeEqAndEq k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem pos_eq_zero {b : B} {θ : ℝ} {j : Pair node impOption imp3} (hb : node j.fn267 = b)
    (hj : ∀ hi : impOption (k b θ) = some j.fn276, j ≠ h.outMemTheorem hi) : j.fn183 pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.fn267 := hb ▸ hθ.1
  exact hj (hk ▸ j.impOption_eq_some) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node impOption imp3)]

private theorem sum_pair_node_impOption [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node impOption imp3 with j.fn276 = i, j.fn183 pos k x θ =
      fn191 (pos '' {a | node a = imp3 i}) θ - fn191 (pos '' absNodeEq node impOption imp3 i) θ := by
  rw [(h.top _).eq_dirProj (Set.toFinite _), (h.out _).eq_dirProj (Set.toFinite _)]
  by_cases hi : impOption (k (imp3 i) θ) = some i
  · have hcap : (h.outMemTheorem hi).fn276 = i := rfl
    rw [sum_eq_single_of_mem (h.outMemTheorem hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.outMem_pos_eq_dirProj]
    intro j hj h6
    obtain rfl := (mem_filter.1 hj).2
    exact h.pos_eq_zero (h.node_eq_imp j) fun _ => h6
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.pos_eq_zero (h.node_eq_imp j) fun hi' => absurd hi' hi

theorem sum_eq2 [DecidableEq C] (i : C) :
    ∑ j : Pair node impOption imp3 with j.fn276 = i, j.fn73 pos k x =
    mul6 (pos '' {a | node a = imp3 i}) - mul6 (pos '' absNodeEq node impOption imp3 i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (fn191 (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (continuous7 ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.fn73, mul6]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.intervalIntegrable_pos_volume_zero j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.sum_pair_node_impOption]

abbrev absNodeEqAnd (pos : A → Plane) (t : Pair node impOption imp3 → ℝ) (b : B) : Set Plane :=
  pos '' {a | node a = b ∧ impOption a = none} ∪
    (fun j => AffineMap.lineMap (pos j.fn267) (pos j.oneTheoremEq) (t j)) '' {j : Pair node impOption imp3 | node j.fn267 = b}

private theorem pos_abs_node_eq [DecidableEq B] (t : Pair node impOption imp3 → ℝ) (b : B) (θ : ℝ) :
    fn191 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.fn267 j) = b, t j * Pair.fn183 pos j k x θ ≤
      fn191 (absNodeEqAnd pos t b) θ := by
  have h8 : IsBounded (absNodeEqAnd pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).eq_dirProj (Set.toFinite _)]
  rcases hi : impOption (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact NSAbsDirProj.dirProj_le h8 (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.pos_eq_zero (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.outMemTheorem hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.outMem_pos_eq_dirProj]
    · refine le_trans (le_of_eq ?_) (NSAbsDirProj.dirProj_le h8 (Or.inr ⟨h.outMemTheorem hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, NSAbsDirProj.dirProj_add_eq_dirProj, NSAbsDirProj.dirProj_smul_eq_mul, NSAbsDirProj.dirProj_sub_eq_dirProj]
      change _ = _ * (dirProj θ (pos (x i θ)) - dirProj θ (pos (k b θ))) + dirProj θ (pos (k b θ))
      ring
    · intro j hj h6
      rw [h.pos_eq_zero (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.fn276 := Option.some.inj (hi.symm.trans hi')
      exact h6

theorem mulSum [DecidableEq B] (t : Pair node impOption imp3 → ℝ) (b : B) :
    mul6 (pos '' {a | node a = b}) - ∑ j with node (Pair.fn267 j) = b, t j * Pair.fn73 pos j k x ≤
      mul6 (absNodeEqAnd pos t b) := by
  have fn94 : IntervalIntegrable (fn191 (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (continuous7 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (fn191 (absNodeEqAnd pos t b)) volume 0 (2 * Real.pi) :=
    (continuous7 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.fn267 j) = b,
      IntervalIntegrable (fun θ => t j * Pair.fn183 pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.intervalIntegrable_pos_volume_zero j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (fn94.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.pos_abs_node_eq t b θ
  rw [intervalIntegral.integral_sub fn94 hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.fn73, mul6, ← mul_div_assoc, ← sum_div]
  linarith

end EqSomeImp

end CoreLib.Networks.NSAbcSetup
