module

public import Arithmetic.CoreLib.Networks.Lemmas8

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAbsEqFinite
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem powerOf_ne_zero {T : fn2 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.powerOf n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem tensorProd_ne_zero {S : fn2 B Z W V X} {T : fn2 B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.tensorProd T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem eq_zero_or_eq {T : fn2 B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.fn39 u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [fn2.fn39, Fintype.prod_boole, ← funext_iff] using congrFun h x

def elimEqGtInlElim (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → fn206 X (fun _ : A => Z × W) p) →
    fn206 (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem powerOf_sumImp_eq_powerOf (T : fn2 B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → fn206 X (fun _ : A => Z × W) p) :
    powerOf n (T.sumImpSum node) x = (T.powerOf n).sumImpSum node fun p => elimEqGtInlElim X Z W A n p (x p) := by
  classical
  simp only [powerOf, fn2.sumImpSum]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem mul_defSum_sumImp_le (F : Flat) (T : fn2 B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → Plane) :
    n * F.val (defSumLogStruct (T.sumImpSum node) y) ≤ F.val (defSumLogStruct ((T.powerOf n).sumImpSum node) y) :=
  F.pow (T.sumImpSum node) y n ▸ F.eq52 (ExistsImpEq.sub' (elimEqGtInlElim X Z W A n) (powerOf_sumImp_eq_powerOf T node n)) y

section Sec55
variable {D : FintypeDecidableEqFintypeDecidableEqFintype B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem absEq_finite (D : FintypeDecidableEqFintypeDecidableEqFintype B) (b : B) : (D.absEqNodePos b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem absNode_finite (D : FintypeDecidableEqFintypeDecidableEqFintype B) (t : D.J → ℝ) (b : B) : (D.absNodeEqAnd t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem nonempty8 (hD : D.And3 ε γ₀) (b : B) : (D.absEqNodePos b).Nonempty :=
  let ⟨a, ha⟩ := hD.field49 b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem absNode_nonempty (hD : D.And3 ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.absNodeEqAnd t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.field49 b
  rcases hc : D.impOption a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.leSumEq i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.impOptionEqSomeImpNode _ _ (hD.impOptionEqSome j)).trans <| (mem_filter.1 hj).2 ▸ (hD.impOptionEqSomeImpNode a i hc).symm.trans ha

omit [Fintype B] in
theorem absNode_subset_convexHull_absEq (hD : D.And3 ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.absNodeEqAnd t b ⊆ convexHull ℝ (D.absEqNodePos b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.fn267 j) ∈ D.absEqNodePos (D.nodeDefEq j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.mem9 j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem nonemptyAnd_eq_gt_convexHull {R : Set Plane} {K S : B → Set Plane} (hK : NonemptyAndIsCompact R K) (hfin : ∀ b, (S b).Finite)
    (h6 : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    NonemptyAndIsCompact R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(h6 b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem halfPerimeter_elimPos_le_halfPerimeter (hD : D.And3 ε γ₀) {y : V → Plane} (hR : ∀ b, D.absEqNodePos b ⊆ convexHullRangeDef y) :
    Flat.halfPerimeter (D.elimPosElimEqGt y) ≤ Flat.halfPerimeter y := by
  refine halfPerimeter_le_halfPerimeter _ _ ?_
  rintro (v | a | j | j)
  · exact (subset_convexHullDefSet y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.fn267 j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.mem9 j)

end Sec55

end CoreLib.Networks.NSAbsEqFinite
