module

public import Arithmetic.CoreLib.ModP.NeImpOpposite
public import Arithmetic.CoreLib.ModP.RelStepMapEndAux

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
open ProjLine FinSystem MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_zero_zMod_eq_zero : ptEmb (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_one_zMod_eq_one : ptEmb (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem ptEmb_eq_infty_eq_infty : ptEmb (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → bool2 M}

open Classical in
theorem frobLimit_zero_onePoint_one (hL : NeImpOpposite p L) (e : ℕ) :
    frobLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (ptEmb p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, ptEmb_eq_zero_zMod_eq_zero, ptEmb_eq_one_zMod_eq_one, ptEmb_eq_infty_eq_infty]
  have h := frobLimit_map_ptEmb_eq p L (ptEmb p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(ptEmb_eq_ptEmb_and p e _).1, nodes, hL.field124, ptEmb_eq_one_zMod_eq_one] at h

theorem dist2 (hL : NeImpOpposite p L) (e : ℕ) (T : Pred8 M) : dist (T.eq27.eqGtTheoremPred.eq20 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → bool2 M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : frobLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.eq27.eqGtTheoremPred.eq20 (1, 1) := by
    refine frobLimit_eq_pointOf p _ z _ T.eq27 ![(0 : K), OnePoint.infty, (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [Data2.mulSum, Pred8.eq27, Pred8.fn6, pointOf]
    · fin_cases v <;> simp [Pred8.eq27, z]
  rw [← fib]
  conv_lhs => rw [← frobLimit_zero_onePoint_one p hL e]
  refine (dist_frobLimit_le_sum_mem_dist p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end CoreLib.ModP.NSMapEndLe
