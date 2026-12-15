module

public import Arithmetic.CoreLib.ProjLine.EqGtTheoremPred
import Arithmetic.CoreLib.ProjLine.DimOfEqZero
public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSAux25
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (D : Data2 M k)

theorem sub_eq_add2 (j : ℕ) : D.fn248 (D.eq_add - j) = j + 1 := by
  rw [Data2.fn248, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem zero_one_ne_zero (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem one_add_sum_prod (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    ExistsFinFintypeEq.fn118 (1 + ∑ v, j v) (∏ v, linFactor (D.g v) 0 ^ j v) w ∈ (D.fn138 (1 + ∑ v, j v)).1 := by
  refine FinSystem.mem_iInf_one_iff.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine ExistsFinFintypeEq.linFactor_zero_pow_mul_mem_one (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (ExistsFinFintypeEq.degree_lt ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => ExistsFinFintypeEq.linFactor_pow_natDegree_le (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem aux194 : ∃ p, D.Pred49 p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => NSAbsOneZero.mul_pointOf_one_add (zero_one_ne_zero D v)).exists
  exact ⟨pointOf s, ne_zero34 s, hs⟩

theorem theoremPred_zero_eq_const : D.theoremPredEq 0 = SatIsSaturatedNamespace.const ⊥ := SatIsSaturatedNamespace.ext (funext fun e => (D.add_zero_eq_bot e).trans (SatIsSaturatedNamespace.const_bot_sub_unit e).symm)
theorem theoremPred_eq_const_top {e : ℕ} (he : 2 * D.eq_add < e) : D.theoremPredEq e = SatIsSaturatedNamespace.const ⊤ :=
  SatIsSaturatedNamespace.ext (funext fun e' => (D.add_eq_top he e').trans (SatIsSaturatedNamespace.const_top_sub_unit e').symm)
theorem theoremPred_le_theoremPred {e e' : ℕ} (h : e ≤ e') : D.theoremPredEq e ≤ D.theoremPredEq e' := D.monotone_add h

theorem dimOf_eq_add_one (𝔟 : SatIsSaturatedNamespace M) (e : ℕ) : FinSystem.dimOf (M := M) (𝔟.b (e + 1) ⊓ D.fn138 (e + 1)) ≤
    FinSystem.dimOf (M := M) (𝔟.b e ⊓ D.fn138 e) + (𝔟.aux41 (D.theoremPredEq (e + 1))).fn262 := by
  obtain ⟨s, hs⟩ := aux194 D
  have hs' : D.Pred49 (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data2.mulSum] at h ⊢
    linear_combination -h)⟩
  rw [NSAbsOneZero.dimOf_eq_dimOf_eq_map_binaryMonomials_add hs.1, LatticeSystem.Sub.pullback_eq_pullback, 𝔟.sat _ _ e (NSAbsOneZero.ne_zero29 hs.1), D.add_one_pullback_eqAdd2 hs', add_comm,
    ← SatIsSaturatedNamespace.dimOf_eq3 _ hs.1]
  refine add_le_add le_rfl (FinSystem.strictMono_dimOf_sub_imp.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (LatticeSystem.Sub.map_le_map2 _ ?_)))
  exact inf_le_inf_left _ (D.le_add16 le_rfl)

theorem dimOf_eq_le_sum (𝔟 : SatIsSaturatedNamespace M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FinSystem.dimOf (M := M) (𝔟.b e ⊓ D.fn138 e) ≤
    ∑ j ∈ Finset.range e, FinSystem.dimOf (M := M) (𝔟.eq20 p ⊓ (D.theoremPredEq (j + 1)).eq20 p) := by
  induction e with
  | zero => simp [NSAbsOneZero.dimOf_eq_zero3]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (dimOf_eq_add_one D 𝔟 e).trans (add_le_add ih (SatIsSaturatedNamespace.aux_le8 _ _ hp))

theorem iInf_step_sub_le (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.theoremPredEq (1 + ∑ v, j v)).eq20 p := by
  intro x hx
  have sat := NSDegNatDegree.DegNatDegreeLe.aux5 (a := D.add3 (1 + ∑ v, j v)) Finset.univ fun v =>
    (NSDegNatDegree.DegNatDegreeLe.mulSum (D.add_isSaturated _) (zero_one_ne_zero D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.add3 (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one]
    convert D.le_add16 le_rfl (one_add_sum_prod D j (w := x ()) (FinSystem.mem_iInf_one_iff.1 hx)) using 1
    funext r
    simp [actOn_eq_sum_smul, mulMatrix, ExistsFinFintypeEq.fn118, linFactor]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.theoremPredEq (1 + ∑ v, j v)).b e).map (binaryMonomials p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [actOn_eq_sum_smul, binaryMonomials]

theorem iInf_step_le_step (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.eqGtTheoremPred.eq20 p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have fn162 : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.eq_add - (∑ v, j v : ℕ) := by
      rw [Data2.eq_add, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => fn162 v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.eqGtTheoremPred.eq20 p).anti le)
    change _ ≤ (D.theoremPredEq (D.fn248 _)).eq20 p
    rw [sub_eq_add2, add_comm]
    exact (iInf_mono fun v => by rw [fn162, ← (D.int v).1]).trans (iInf_step_sub_le D j p)
  · obtain ⟨v, fn94⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 fn94)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end NSAux25
end ProjLine
end CoreLib
