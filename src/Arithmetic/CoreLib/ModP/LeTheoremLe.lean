module

public import Arithmetic.CoreLib.ModP.DefZeroAndNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq11
open MetricCone Convexity VecImpCovec

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
theorem aux412 {d : FintypeSubApp a b} {X Y Z : VecImpCovec a} {X' Y' Z' : VecImpCovec b} (h : Eq4 X Y Z)
    (hX : d.Pred10 X X') (hY : d.Pred10 Y Y') (eqGt5 : d.Pred10 Z Z') : Eq4 X' Y' Z' := by
  have hc := (hX.zeroAnd11 hY h.1).1
  have hb := hX.aux16 hY h (box3 hc)
  exact ⟨hc, eqGt5.1.trans hb.1.symm, eqGt5.2.trans hb.2.symm⟩
theorem pred92 (d : FintypeSubApp a b) (X : VecImpCovec a) (h : inner_ (d.unit2 (X.f 0)) (d.unit2 (X.h 0)) = -nrm (X.f 0) ^ 2) :
    d.Pred64 X := by
  refine eq_zero49 ?_ ?_
  · rw [FintypeSubApp.unit2, FintypeSubApp.unit2, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, (nrm_eq_nrm_and X.opposite2).1]
  · rw [h, FintypeSubApp.unit2, nrm_unit_eq_nrm3]
end Images

inductive Struct17 : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty Struct17 := ⟨.adj 0⟩
theorem struct_exists_ge_eq : ∃ τ : ℕ → Struct17, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat Struct17
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure Imp4 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : Struct25 K (GLfin p)
  G : ℕ → VecImpCovec O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, ZeroAndZero (G i) (G j)
section Snoc
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {G : ℕ → VecImpCovec a} {n : ℕ} {W : VecImpCovec a}
def leTheoremLe (G : ℕ → VecImpCovec a) (n : ℕ) (W : VecImpCovec a) (i : ℕ) : VecImpCovec a := if i ≤ n then G i else W
theorem leTheorem_eq {i : ℕ} (h : i ≤ n) : leTheoremLe G n W i = G i := ite_eq_left h
theorem leTheorem_add_one_eq : leTheoremLe G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem zeroAnd_leTheorem (h : ∀ i ≤ n, ∀ j ≤ n, ZeroAndZero (G i) (G j)) (hW : ∀ i ≤ n, ZeroAndZero (G i) W) (i j : ℕ) :
    ZeroAndZero (leTheoremLe G n W i) (leTheoremLe G n W j) := by
  unfold leTheoremLe
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.zeroAnd13]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def Eq19 {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} (G : ℕ → VecImpCovec a) (n : ℕ) : Struct17 → Prop
  | .comb i j s t => i ≤ n → j ≤ n → Eq4 ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → CompatEqSection (G i) (G (n + 1))
private theorem le_pred_and {n : ℕ} (S : Imp4 K p n) (W : VecImpCovec S.O.a) (hW : ∀ i ≤ n, ZeroAndZero (S.G i) W) (t : Struct17)
    (h : Eq19 (leTheoremLe S.G n W) n t) :
    ∃ (T : Imp4 K p (n + 1)) (d : FintypeSubApp S.O.a T.O.a), (∀ i ≤ n, d.Pred10 (S.G i) (T.G i)) ∧ Eq19 T.G n t :=
  ⟨⟨S.O, leTheoremLe S.G n W, fun i _ j _ => zeroAnd_leTheorem S.compat hW i j⟩, (HomTov747052DimOf.aux37 _).eq54,
    fun i hi => by simp only [leTheorem_eq hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem Imp4.aux29 {n : ℕ} (S : Imp4 K p n) (t : Struct17) :
    ∃ (T : Imp4 K p (n + 1)) (d : FintypeSubApp S.O.a T.O.a), (∀ i ≤ n, d.Pred10 (S.G i) (T.G i)) ∧ Eq19 T.G n t := by
  have idle : ∀ i ≤ n, ZeroAndZero (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := box3 ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, ZeroAndZero (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [VecImpCovec.one_ge_zero_smul] using (S.compat k hk l hl).smul c 1
      refine le_pred_and S _ (fun k hk => (hs.zeroAnd11 (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [leTheorem_eq hi, leTheorem_eq hj, leTheorem_add_one_eq]
    · exact le_pred_and S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, Pred33, hP, memCompatEqSmul⟩ := fn11 S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → VecImpCovec O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at Pred33 hP memCompatEqSmul
      have hc : ∀ k ≤ n, ∀ l ≤ n, ZeroAndZero (G k) (G l) := fun k hk l hl =>
        ((Pred33 ⟨k, hk⟩).zeroAnd11 (Pred33 ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', leTheoremLe G n P, fun k _ l _ => zeroAnd_leTheorem hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [leTheorem_eq hk]
        exact Pred33 ⟨k, hk⟩
      · change CompatEqSection (leTheoremLe G n P i) (leTheoremLe G n P (n + 1))
        rwa [leTheorem_eq h, leTheorem_add_one_eq]
    · exact le_pred_and S _ idle _ fun hi => absurd hi h

end CoreLib.ModP.NSEq11
