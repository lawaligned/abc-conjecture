module

public import Arithmetic.CoreLib.Networks.ConvexHullRangeDef
public import Arithmetic.CoreLib.Networks.ElimEqGtInlInr

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSDivEqNone
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : FintypeDecidableEqFintypeDecidableEqFintype B} {ε γ₀ G : ℝ} {R : Set Plane}

def eqEq21 (D : FintypeDecidableEqFintypeDecidableEqFintype B) (t : D.J → ℝ) : DivEqNone D → Plane := Sum.elim (fun a => D.pos a) fun j => D.fn164 j (t j)

theorem absEq_elimEq_eqEq_eq (t : D.J → ℝ) (b : B) : absEqVariable (elimEqGtNodeAbbrev D) (eqEq21 D t) b = D.absNodeEqAnd t b := by
  ext p
  simp [absEqVariable, FintypeDecidableEqFintypeDecidableEqFintype.absNodeEqAnd, elimEqGtNodeAbbrev, eqEq21, and_assoc]

theorem mul_absNode_eq_halfPerimeter (t : D.J → ℝ) (b : B) : mul6 (D.absNodeEqAnd t b) = Flat.halfPerimeter fun h : {h // elimEqGtNodeAbbrev D h = b} => eqEq21 D t h := by
  rw [halfPerimeter_eq_mul_range2, ← absEq_elimEq_eqEq_eq, absEqVariable, Set.image_eq_range]
  rfl

theorem surjective_elimEq (hD : D.And3 ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (elimEqGtNodeAbbrev D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.field49 b
  rcases hc : D.impOption a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.leSumEq i)).ne'
    refine ⟨.inr j, (hD.impOptionEqSomeImpNode _ _ (hD.impOptionEqSome j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.impOptionEqSomeImpNode a i hc]

section mem
variable (hD : D.And3 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.absEqNodePos b ⊆ R)

include hR in
theorem pos_mem (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem mem9 (j : D.J) : D.fn200 j ∈ R := convexHull_min (hR _) hc (hD.mem9 j)

include hD hc hR in
theorem eqEq_eq_gt_mem (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, eqEq21 D (fun j => t j) h ∈ R
  | .inl a => pos_mem hR a
  | .inr j => hc.lineMap_mem (pos_mem hR _) (mem9 hD hc hR j) (t j).2

def eqGtDefImpFintypeImp (t : D.J → Set.Icc (0 : ℝ) 1) (h : DivEqNone D) : R := ⟨eqEq21 D (fun j => t j) h, eqEq_eq_gt_mem hD hc hR t h⟩

def subSub (ψ : ImpFintypeDecidableEq R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // elimEqGtNodeAbbrev D h = b} => eqGtDefImpFintypeImp hD hc hR t h) - mul6 (D.absNodeEqAnd (fun j => t j) b)

end mem

def sub2 (D : FintypeDecidableEqFintypeDecidableEqFintype B) (t : D.J → ℝ) : ℝ := ∑ b, (mul6 (D.absEqNodePos b) - mul6 (D.absNodeEqAnd t b))

def shift (D : FintypeDecidableEqFintypeDecidableEqFintype B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (eqEq21 D t h) (eqEq21 D t' h)

theorem zero_le_shift (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem continuous_eq_gt (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem shift_eq_zero (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem aux312 (t t' : D.J → ℝ) (b : B) :
    |mul6 (D.absNodeEqAnd t b) - mul6 (D.absNodeEqAnd t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (eqEq21 D t h) (eqEq21 D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (eqEq21 D t h) (eqEq21 D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [mul_absNode_eq_halfPerimeter, mul_absNode_eq_halfPerimeter, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨halfPerimeter_le_halfPerimeter_add _ _ (zero_le_shift t t') fun v => h v,
    halfPerimeter_le_halfPerimeter_add _ _ (zero_le_shift t t') fun v => dist_comm (eqEq21 D t v) _ ▸ h v⟩

theorem eq_gt_mul_absNode (b : B) : Continuous fun t : D.J → ℝ => mul6 (D.absNodeEqAnd t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => aux312 t t' b) ?_
  simpa [shift_eq_zero] using ((continuous_eq_gt t').tendsto t').const_mul Real.pi

theorem continuous_sub : Continuous (sub2 D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (eq_gt_mul_absNode b)

theorem sub_le_sum_mul (t : D.J → ℝ) : sub2 D t ≤ ∑ b, mul6 (D.absEqNodePos b) :=
  sum_le_sum fun b _ => sub_le_self _ (mul_absNode_eq_halfPerimeter t b ▸ zero_le_halfPerimeter _)

variable (F : Flat) (hD : D.And3 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.absEqNodePos b ⊆ R)

theorem impFintype_pullback {ψ : ImpFintypeDecidableEq R B G} (hψ : ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id) :
    ψ.ImpFintypeDecidableEqFintypeImp (F.toImpZeroImp.pullback Subtype.val) id id := fun T y => hψ T y

theorem zero_le_subSub (hγ : 0 < γ₀) {ψ : ImpFintypeDecidableEq R B G} (hψ : ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ subSub hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := surjective_elimEq hD hγ b
  have : Nonempty {h // elimEqGtNodeAbbrev D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.le166 (impFintype_pullback F hψ) b fun h : {h // elimEqGtNodeAbbrev D h = b} => eqGtDefImpFintypeImp hD hc hR t h
  rw [ImpZeroImp.pullback_eq_comp, F.eq_halfPerimeter] at h1
  rw [subSub, mul_absNode_eq_halfPerimeter, sub_nonneg]
  exact h1

theorem div_elimEq_eq_gt (hG : 0 < G) {ψ : ImpFintypeDecidableEq R B G} (hψ : ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // elimEqGtNodeAbbrev D h = b} => eqGtDefImpFintypeImp hD hc hR t' h) ≤
      (ψ.I b fun h : {h // elimEqGtNodeAbbrev D h = b} => eqGtDefImpFintypeImp hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.le_add_sum hG (impFintype_pullback F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [ImpZeroImp.pullback_eq, F.eqDist]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (elimEqGtNodeAbbrev D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (eqEq21 D (fun j => t j) h) (eqEq21 D (fun j => t' j) h)).symm

theorem of_exists3 (hγ : 0 < γ₀) (hG : 0 < G) (T : fn2 B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : ImpFintypeDecidableEq R B G),
      And2 F (fun b => convexHull ℝ (D.absNodeEqAnd (fun j => t j) b)) ψ → e₀ + κ * sub2 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : ImpFintypeDecidableEq R B G), ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id →
      e₀ - η + κ * sub2 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, subSub hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := ImpFintypeDecidableEq.aux363 hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have i1 : ψ'.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => zero_le_subSub F hD hc hR hγ (hψ n) (t n)
  have h6 : ∀ b, Tendsto (fun n => subSub hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, mul6 (D.absEqNodePos b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sum_mul (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).zero_le29 T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // elimEqGtNodeAbbrev D h = b} => eqGtDefImpFintypeImp hD hc hR t' h) ≤
      mul6 (D.absNodeEqAnd (fun j => t' j) b) := fun b => by
    have h1 := ((h6 b).add (((eq_gt_mul_absNode b).tendsto _).comp ht)).add
      (((continuous_eq_gt fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [shift_eq_zero, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := div_elimEq_eq_gt F hD hc hR hG (hψ n) (t n) t' b
    simp only [subSub, Function.comp, sub_add_cancel]
    exact h2
  have hadm := and_eq_gt_convexHull F hG i1 (surjective_elimEq hD hγ) (eqGtDefImpFintypeImp hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg mul6 (absEq_elimEq_eqEq_eq _ b).symm)
  have h8 : ∀ b, absEqVariable (elimEqGtNodeAbbrev D) (Subtype.val ∘ eqGtDefImpFintypeImp hD hc hR t') b = D.absNodeEqAnd (fun j => t' j) b :=
    absEq_elimEq_eqEq_eq _
  simp only [h8] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * sub2 D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((continuous_sub.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end CoreLib.Networks.NSDivEqNone
