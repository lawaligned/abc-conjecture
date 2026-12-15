module

public import Arithmetic.CoreLib.ModP.LeTheoremLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq11
open MetricCone Convexity VecImpCovec

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem aux292 (S : ∀ n, Imp4 K p n) (d : ∀ n, FintypeSubApp (S n).O.a (S (n + 1)).O.a)
    (Pred33 : ∀ n, ∀ i ≤ n, (d n).Pred10 ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : Struct25 K (GLfin p)) (l : ∀ n, FintypeSubApp (S n).O.a Ω.a) (Y : ℕ → VecImpCovec Ω.a),
      ∀ n, ∀ i ≤ n, (l n).Pred10 ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := eq_of_exists6 (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, nrm (((S n).G i).f 0) = nrm (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(Pred33 n i hn).1, FintypeSubApp.unit2, nrm_unit_eq_nrm3, ih]
  have pred5 : ∀ i, (l i).Pred64 ((S i).G i) := fun i =>
    pred92 _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(Pred33 n i hn).1, (Pred33 n i hn).2, by rw [← norm i n hn]; exact (nrm_eq_nrm_and ((S n).G i).opposite2).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (pred5 i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact pred_map2 _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (Pred33 n i hn).1, comm], by rw [ih.2, (Pred33 n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem Eq19.aux462 {n : ℕ} {S : Imp4 K p (n + 1)} {t : Struct17} (h : Eq19 S.G n t) {Ω : Struct25 K (GLfin p)}
    {l : FintypeSubApp S.O.a Ω.a} {Y : ℕ → VecImpCovec Ω.a} (hl : ∀ i ≤ n + 1, l.Pred10 (S.G i) (Y i)) : Eq19 Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => aux412 (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).aux462 S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem pred_zero_and_zeroAnd (O : Struct25 K (GLfin p)) (X : VecImpCovec O.a) (τ : ℕ → Struct17) :
    ∃ (Ω : Struct25 K (GLfin p)) (d : FintypeSubApp O.a Ω.a) (Y : ℕ → VecImpCovec Ω.a), d.Pred10 X (Y 0) ∧
      (∀ i j, ZeroAndZero (Y i) (Y j)) ∧ ∀ n, Eq19 Y n (τ n) := by
  choose next d Pred33 done using fun n (S : Imp4 K p n) => S.aux29 (τ n)
  let S : ∀ n, Imp4 K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.zeroAnd13⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := aux292 S (fun n => d n (S n)) fun n => Pred33 n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).aux462 (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).zeroAnd11 (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end CoreLib.ModP.NSEq11
