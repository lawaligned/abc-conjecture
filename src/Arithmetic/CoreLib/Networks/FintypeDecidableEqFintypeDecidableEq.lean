module

public import Arithmetic.CoreLib.Networks.AbsEqVariable
import Arithmetic.CoreLib.Networks.AbcSetup
import Arithmetic.CoreLib.Networks.AbsNodeEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B : Type} [Fintype B] [DecidableEq B]

structure FintypeDecidableEqFintypeDecidableEqFintype (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [arg70 : Fintype A]
  [arg62 : DecidableEq A]
  [arg42 : Fintype C]
  [arg5 : DecidableEq C]
  [arg27 : Fintype J]
  [arg12 : DecidableEq J]
  node : A → B
  pos : A → Plane
  impOption : A → Option C
  imp3 : C → B
  fn267 : J → A
  imp5 : J → C
  fn200 : J → Plane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] FintypeDecidableEqFintypeDecidableEqFintype.arg70 FintypeDecidableEqFintypeDecidableEqFintype.arg62 FintypeDecidableEqFintypeDecidableEqFintype.arg42 FintypeDecidableEqFintypeDecidableEqFintype.arg5 FintypeDecidableEqFintypeDecidableEqFintype.arg27 FintypeDecidableEqFintypeDecidableEqFintype.arg12

namespace FintypeDecidableEqFintypeDecidableEqFintype
variable (D : FintypeDecidableEqFintypeDecidableEqFintype B)

def absEqNodePos (b : B) : Set Plane := absEqVariable D.node D.pos b
def nodeDefEq (j : D.J) : B := D.node (D.fn267 j)
def fn115 (j : D.J) : ℝ := dist (D.pos (D.fn267 j)) (D.fn200 j)
def sumEqDef (i : D.C) : ℝ := ∑ j with D.imp5 j = i, D.γ j
def fn164 (j : D.J) (t : ℝ) : Plane := AffineMap.lineMap (D.pos (D.fn267 j)) (D.fn200 j) t
def absNodeEqAnd (t : D.J → ℝ) (b : B) : Set Plane :=
  D.pos '' {a | D.node a = b ∧ D.impOption a = none} ∪ (fun j => D.fn164 j (t j)) '' {j | D.nodeDefEq j = b}
def Pred41 (i : D.C) : Set Plane :=
  D.pos '' {a | D.node a = D.imp3 i ∧ D.impOption a ≠ some i} ∪ D.fn200 '' {j | D.imp5 j = i}
def NeNoneOr (a : D.A) : Prop := D.impOption a ≠ none ∨ D.pt (D.node a) = true

structure And3 (ε γ₀ : ℝ) : Prop where
  field49 : Function.Surjective D.node
  impOptionEqSomeImpNode : ∀ a i, D.impOption a = some i → D.node a = D.imp3 i
  impOptionEqSome : ∀ j, D.impOption (D.fn267 j) = some (D.imp5 j)
  impEqFalse : ∀ i, D.pt (D.imp3 i) = false
  eqTrueImp : ∀ b, D.pt b = true → mul6 (D.absEqNodePos b) = 0
  mem9 : ∀ j, D.fn200 j ∈ convexHull ℝ (D.absEqNodePos (D.nodeDefEq j))
  zeroLt12 : ∀ j, 0 < D.fn115 j
  zeroLe3 : ∀ j, 0 ≤ D.γ j
  leSumEq : ∀ i, γ₀ ≤ D.sumEqDef i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    mul6 (D.absEqNodePos b) - ∑ j with D.nodeDefEq j = b, t j * D.γ j ≤ mul6 (D.absNodeEqAnd t b)
  rem : ∀ i, mul6 (D.Pred41 i) ≤ mul6 (D.absEqNodePos (D.imp3 i)) - D.sumEqDef i
  small : ∑ i, mul6 (D.pos '' {a | D.impOption a = some i}) ≤ ε
  eq15 : ∀ b, (∃ a, D.node a = b ∧ D.NeNoneOr a) ∧ mul6 (D.absEqNodePos b) - ε ≤ mul6 (D.pos '' {a | D.node a = b ∧ D.NeNoneOr a})

end FintypeDecidableEqFintypeDecidableEqFintype

section Sec44
open NSAbcSetup
variable {K : B → Set Plane} {ε r γ₀ : ℝ} {P : B → Finset Plane}

private theorem option_impOption_eq_some (hC : R_posZeroLt K ε P r γ₀) (V : B → Finset Plane) :
    ∃ impOption : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, impOption a = some i ↔ a.1 = i.1 ∧ (a.2 : Plane) ∈ Metric.ball (i.2 : Plane) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : Plane) ∈ Metric.ball (i.2 : Plane) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : Plane) ∈ Metric.ball (i.2 : Plane) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : Plane) ∈ Metric.ball (i'.2 : Plane) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra h6
      have x2 := hC.field16 b p' hp' p hp fun hpp => h6 (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : Plane), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem aux355 (hC : R_posZeroLt K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset Plane) (h6 : ∀ b, (V b).Nonempty) (h8 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set Plane) ⊆ K b)
    (h9 : ∀ b, mul6 (K b) - γ₀ ≤ mul6 (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : FintypeDecidableEqFintypeDecidableEqFintype B, D.And3 ε γ₀ ∧ ∀ b, D.absEqNodePos b = V b := by
  classical
  obtain ⟨impOption, hcap⟩ := option_impOption_eq_some hC V
  let pos : (Σ b, V b) → Plane := fun a => a.2
  have h11 : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have h10 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have h14 : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (h6 b).choose_spec⟩, rfl⟩
  have h15 : ∀ (i : Σ b, P b) a, a ∈ absNodeEq Sigma.fst impOption Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : Plane) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => memMax pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (h14 b)
  choose x hx using fun i : Σ b, P b => memMax pos (Set.toFinite (absNodeEq Sigma.fst impOption Sigma.fst i)) <|
    let ⟨q, hq, x2⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (h15 _ _).2 ⟨rfl, x2⟩⟩
  have hM : EqSomeImp Sigma.fst pos impOption Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.aux215 (node := Sigma.fst) (impOption := impOption) (imp3 := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst impOption Sigma.fst)
  let D : FintypeDecidableEqFintypeDecidableEqFintype B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst impOption Sigma.fst, node := Sigma.fst, pos := pos,
      impOption := impOption, imp3 := Sigma.fst, fn267 := Pair.fn267, imp5 := Pair.fn276, fn200 := fun j => pos j.oneTheoremEq,
      γ := fun j => j.fn73 pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.sumEqDef i = mul6 (D.absEqNodePos i.1) - mul6 (pos '' absNodeEq Sigma.fst impOption Sigma.fst i) := hM.sum_eq2
  have h16 : ∀ b, (K b).Subsingleton → mul6 (D.absEqNodePos b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := h6 b
    have hsub : (V b : Set Plane).Subsingleton := hb.anti (hVK b)
    exact (congrArg mul6 ((h10 b).trans (hsub.eq_singleton_of_mem hq))).trans (mul_eq_zero19 q)
  have h17 : ∀ b p (hp : p ∈ P b), D.NeNoneOr ⟨b, p, h8 b hp⟩ := fun b p hp => Or.inl <| by
    have : impOption ⟨b, p, h8 b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨h14, hM.impOptionEqSomeImpNode, Pair.impOption_eq_some, fun i => ?_, fun b hb => h16 b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.zero_le30, fun i => ?_, fun t _ b => hM.mulSum t b, fun i => ?_, ?_,
    fun b => ?_⟩, h10⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.oneTheoremEq, j.oneTheorem_mem_absNode_node.1.trans (hM.node_eq_imp j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((h15 _ _).1 j.oneTheorem_mem_absNode_node).2 ?_
    exact (show pos j.fn267 = pos j.oneTheoremEq from heq) ▸ ((hcap _ _).1 j.impOption_eq_some).2
  ·
    have h18 : mul6 (pos '' absNodeEq Sigma.fst impOption Sigma.fst i) ≤ mul6 (K i.1 \ Metric.ball i.2 r) := by
      refine mul_le_mul10 ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((h15 _ _).1 ha).1 ▸ h11 a, ((h15 _ _).1 ha).2⟩
    have hV : mul6 (D.absEqNodePos i.1) = mul6 (V i.1) := congrArg mul6 (h10 i.1)
    linarith [hγ i, hC.field32 i.1 i.2 i.2.2, h9 i.1]
  ·
    have h18 : D.Pred41 i = pos '' absNodeEq Sigma.fst impOption Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.oneTheoremEq, j.oneTheorem_mem_absNode_node, rfl⟩
    rw [h18, hγ, sub_sub_cancel]
  ·
    have h19 : ∀ i : Σ b, P b, mul6 (pos '' {a | impOption a = some i}) ≤ Real.pi * r := fun i => by
      have h := mul_le_mul_add (K := pos '' {a | impOption a = some i}) (K' := {(i.2 : Plane)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [mul_eq_zero19, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => h19 i).trans ?_
    simpa using hC.small
  ·
    have h20 : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.NeNoneOr a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := h14 b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [h16 _ hb, zero_le_mul h20]⟩
    · obtain ⟨⟨p, hp⟩, x3⟩ := hC.full b hb
      have h1 : mul6 (D.absEqNodePos b) ≤ mul6 (K b) := mul_le_mul10 ((h10 b).subset.trans (hVK b)) (hK b)
      have h2 : mul6 (P b) ≤ mul6 (pos '' {a | a.1 = b ∧ D.NeNoneOr a}) :=
        mul_le_mul10 (fun q hq => ⟨⟨b, q, h8 b hq⟩, ⟨rfl, h17 b q hq⟩, rfl⟩) h20
      exact ⟨⟨_, rfl, h17 b p hp⟩, by linarith⟩

end Sec44

theorem and_set_plane_subset (K : B → Set Plane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset Plane, (∀ b, (S b : Set Plane) ⊆ K b) →
      ∃ D : FintypeDecidableEqFintypeDecidableEqFintype B, D.And3 ε γ₀ ∧ ∀ b, (S b : Set Plane) ⊆ D.absEqNodePos b ∧ D.absEqNodePos b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := NSAbcSetup.rPos K hK' hε
  refine ⟨γ₀, hC.zeroLt3, fun S hS => ?_⟩
  choose V h6 x2 h8 hVK h9 hout using hC.nonempty_and_subset_and hK' S hS
  obtain ⟨D, hD, h10⟩ := aux355 hC hε (fun b => (hK b).2.1.isBounded) V h6 h8 hVK h9 hout
  exact ⟨D, hD, fun b => h10 b ▸ ⟨coe_subset.2 (x2 b), hVK b⟩⟩

end CoreLib.Networks
