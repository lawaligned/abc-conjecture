module

public import Arithmetic.CoreLib.Networks.AbsEqVariable
public import Arithmetic.CoreLib.Networks.LogAbsExists

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSDivEqTheorem
open Flat (halfPerimeter)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem sumEq_eq_gt_zero (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    sumEqOne T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [sumEqOne, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def eq15 (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := sumEqOne T A fun p => x (h p) p.1

theorem ne_zero27 [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : eq15 h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [eq15, sumEq_eq_gt_zero T (Classical.arbitrary A)] using hx

theorem defSum_sumEq_comp_le {Q : Type} (F : ImpZeroImp Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (defSumLogStruct (sumEqOne T A) (y ∘ h)) ≤ F.val (defSumLogStruct (eq15 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.eq52 (ExistsImpEq.aux36 (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (sumEqOne T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, sumEq_eq_gt_zero T a₀]
    refine ite_eq_right fun x2 => hz fun p v a ha => ?_
    have h1 := x2 v a
    have h2 := x2 v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem mul_sum_mem_eq {K : B → Set Plane} (hK : ∀ b, (K b).Finite) (h6 : ∀ b, (K b).Nonempty) (s : Finset B) :
    mul6 (∑ b ∈ s, K b) = ∑ b ∈ s, mul6 (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, h6 b⟩
  induction s using Finset.induction_on with
  | empty => exact mul_eq_zero19 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, mul_add_eq_mul4 (hK b).isBounded (hsum s).1.isBounded (h6 b) (hsum s).2, ih]

abbrev DivEqTheorem (node : A → B) : Type := ∀ b, {a // node a = b}

theorem nonempty_divEq {node : A → B} (hn : Function.Surjective node) : Nonempty (DivEqTheorem node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem halfPerimeter_divEq_eq_gt [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → Plane) : halfPerimeter (fun a : DivEqTheorem node => ∑ b, pos (a b)) = ∑ b, mul6 (absEqVariable node pos b) := by
  rw [halfPerimeter_eq_mul_range2, ← mul_sum_mem_eq (K := absEqVariable node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg mul6 (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem defSum_allEq_eq_abs (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → Plane)
    (pos : A → Plane) (b : B) :
    G.val (defSumLogStruct (allEq (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      mul6 (absEqVariable node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.defSum_allEq_eq_gt, G.eq_halfPerimeter, halfPerimeter_eq_mul_range2]
  congr 2
  ext p
  simp [absEqVariable]

theorem card_mul_defSum_le (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → Plane)
    (o : ι → Plane) (h6 : V → Plane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • h6 v) :
    Fintype.card ι * G.val (defSumLogStruct T h6) ≤ ∑ i, G.val (defSumLogStruct T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.plane_eq_gt_defSum T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have x2 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = h6 := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have h8 : ∀ i, G.val (defSumLogStruct T fun v => y i v + -o i) = G.val (defSumLogStruct T (y i)) := fun i =>
    G.eq_gt_add_eq2 (defSumLogStruct T (y i)) _
  simp only [x2, h8, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end CoreLib.Networks.NSDivEqTheorem
