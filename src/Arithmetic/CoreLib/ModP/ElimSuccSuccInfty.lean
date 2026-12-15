module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEqGt
import Arithmetic.CoreLib.ModP.Count

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
open VecImpCovec
namespace NSInvEqAnd
variable (X : VecImpCovec a)

def succSuccAddSmul (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (lmapDomainDefCovec succSucc_injectiveTheorem (absInftyEqGtOne i) + r • e p 0)
def elimDefZMod (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (succSuccAddSmul X i)
def elimSuccSuccInfty (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (succSuccAddSmul X OnePoint.infty r') fun s => succSuccAddSmul X s (r + s * r')

section Struct36
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem nrm_succSucc_eq_nrm (i r) : nrm (succSuccAddSmul X i r) = nrm (X.f 0) := by
  refine X.nrm_eq2 fun h => ?_
  cases i with
  | infty => simpa [absInftyEqGtOne] using congrArg (coordFn p 2) h
  | coe s => simpa [absInftyEqGtOne] using congrArg (coordFn p 1) h
theorem smul_infty_onePoint_eq_zero_and_elimDef : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, elimDefZMod X (X.f 0) i = fun t => X.F (absEqGt2 (absInftyEqGtOne i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := smul_onePoint_zMod_eq (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, elimDefZMod, absEqGt2]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, elimDefZMod, absEqGt2, succSuccAddSmul]
    · rw [h₃ t ht, ← X.zModNeZeroImpSmul t _ ht]
      simp [elimDefZMod, absEqGt2, succSuccAddSmul, smul_inv_smul₀ ht, add_comm]
theorem elimSucc_eq_gt_eqGt (r r' : ZMod p) :
    elimSuccSuccInfty X r r' = fun t => X.F (eqGt20 (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [elimSuccSuccInfty, succSuccAddSmul, eqGt20, absInftyEqGtOne]
  | coe t =>
    simp only [elimSuccSuccInfty, succSuccAddSmul, eqGt20, absInftyEqGtOne, OnePoint.elim_some, map_add, _root_.map_smul, lmapDomain_eq, succSucc_eq_add_one]
    congr 1
    module
theorem sum_dist_elimDef_eq (y y' : M.F) (i) : ∑ t, dist (elimDefZMod X y i t) (elimDefZMod X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end Struct36

theorem eq_gt_eqGt_one (g : GLfin p) : fn233 (fun s => X.F (eqGt20 (g.1 (e p 0)) (g.1 (e p 1)) s)) = nrm X.fieldEqGt := by
  rw [nrm_fieldEq_eq_gt, ← eq_gt_eq13 (fun s => X.F (absInftyEqGtOne s)) (a.hom g) (a.dimOf g Unit)]
  refine congrArg fn233 (funext fun s => ?_)
  rw [← one_eqGt_eq_eqGt, ← absInfty_eq, ← X.gLfinNeZeroImpUnit g _ (absInfty_ne_zero2 s), SysAction.unit2]
theorem elimSucc_eq_nrm_fieldEq (r r' : ZMod p) : fn233 (elimSuccSuccInfty X r r') = nrm X.fieldEqGt := by
  obtain ⟨g, h₁, h₂⟩ := one_zero_eq_and_one_eq (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [elimSucc_eq_gt_eqGt, ← h₁, ← h₂, eq_gt_eqGt_one]

namespace Zero6
variable {X} {j : ℕ} {c : OppositePair M} {η : ℝ} (h : Zero6 X j c η)
include h
theorem nrm_eqGt_absInfty_eq (i) : nrm (eqGtAbsEq X j c (absInftyEqGtOne i)) = nrm X.fieldEqGt := by
  obtain ⟨g, hg⟩ := one_zero_eq_absInfty i
  rw [← hg, ← h.unit_theoremG_succSucc_eqGt g (ne_zero12 0), SysAction.unit2, nrm_eq_nrm16, nrm_eqGt_zero_eq]
theorem nrm_fieldEq_sub_le (i) : nrm X.fieldEqGt - η ≤ fn233 (elimDefZMod X (((Struct34.frobIter K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := smul_infty_onePoint_eq_zero_and_elimDef X
  have subLe := le_add_sum_dist2 (elimDefZMod X (X.f 0) i) (elimDefZMod X (((Struct34.frobIter K p).Q j)⁻¹ • c.z) i)
  rw [sum_dist_elimDef_eq, dist_comm, eq, eq_gt_smul_eq2 fun s => X.F (absEqGt2 (absInftyEqGtOne i) s), ← nrm_mapPt_eq _ j (0 : K) c,
    ← eqGtAbsEq, h.nrm_eqGt_absInfty_eq] at subLe
  linarith [h.imp2]
theorem dist_mapPt_elimDef_frobIter (i) : dist ((mapPtEmbEq (elimDefZMod X (((Struct34.frobIter K p).Q j)⁻¹ • c.z) i)).fn275 j OnePoint.infty c)
    (eqGtAbsEq X j c (absInftyEqGtOne i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := smul_infty_onePoint_eq_zero_and_elimDef X
  have fib : eqGtAbsEq X j c (absInftyEqGtOne i) = (mapPtEmbEq (elimDefZMod X (X.f 0) i)).fn275 j OnePoint.infty c := by
    rw [eq, ← ptEmb_eq_infty_eq_infty (p := p), mapPt_eq_gt_smul_ptEmb_eq_mapPt fun s => X.F (absEqGt2 (absInftyEqGtOne i) s), hγ, ptEmb_eq_zero_zMod_eq_zero, eqGtAbsEq]
  rw [fib]
  exact (DefEqEq.dist_le_dist6 ..).trans ((dist_mapPt_le_sum ..).trans ((sum_dist_elimDef_eq ..).trans_le h.imp2))
theorem nrm_field_eq_gt : nrm (field19 (fun i => (mapPtEmbEq (elimDefZMod X (((Struct34.frobIter K p).Q j)⁻¹ • c.z) i)).fn275 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((Struct34.frobIter K p).Q j)⁻¹ • c.z') ≤
    fn233 (fun s => eqGtAbsEq X j c (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((Struct34.frobIter K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (mapPtEmbEq (elimDefZMod X (δ • c.z) i)).fn275 j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have opposite2 : RFiltration.Opposite (δ • c.z') (δ • c.z) := smul_zero2 ((eq70 _ _).trans c.opposite2) δ
  have pred5 (i) : RFiltration.Pred64 (δ • c.z') (δ • c.z) (H i) :=
    (opposite2.eq_pred_iff _).2 (Struct39.smul8 (Struct39.symm ((c.opposite2.eq_pred_iff _).1 (DefEqEq.pred89 _ _ _ _))) δ)
  have imp2 (i) : dist (H i ⊞₂ t • δ • c.z') (eqGtAbsEq X j c (absInftyEqGtOne i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (dist_dist2 ..).trans (add_le_add (h.dist_mapPt_elimDef_frobIter i) ?_)
    rw [MetricCone.dist_smul_eq_mul_dist]
    exact mul_le_mul_of_nonneg_left h.distFrobIterInv t.2
  have keep := field_eq_gt_smul H opposite2 pred5 t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← fn233]
  refine (le_add_sum_dist2 _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => imp2 i).trans_eq ?_))
  rw [sum_onePoint_zMod_eq_add_one_mul, mul_add, ← mul_assoc, ht']; ring
theorem eq_gt_absInfty_zero : fn233 (fun s => eqGtAbsEq X j c (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * nrm X.fieldEqGt + p * nrm (X.f 0) := by
  have label (s) : nrm (eqGtAbsEq X j c (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      nrm X.fieldEqGt + p / (p + 1) * nrm (X.f 0) := by
    have := dist_dist2 (eqGtAbsEq X j c (absInftyEqGtOne s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [zero_eq, ← nrm, ← nrm, ← nrm, h.nrm_eqGt_absInfty_eq, nrm_smul_eq_mul_nrm, X.nrm_eq_nrm6 (isFinCovec_coordFn 0)] at this
    exact_mod_cast this
  refine (le_sum_nrm _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [sum_onePoint_zMod_eq_add_one_mul]; field_simp
theorem aux38 : (p ^ 2 + p + 1) * (X.fn109 - p * nrm (X.f 0) ^ 2) ≤
    fn233 (fun s => eqGtAbsEq X j c (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * nrm X.fieldEqGt) + p * (2 * η * nrm (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * nrm X.fieldEqGt + p * nrm (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((Struct34.frobIter K p).Q j)⁻¹
  have count : ∑ i, nrm (mapPtEmbEq (elimDefZMod X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', nrm (mapPtEmbEq (elimSuccSuccInfty X r r')) ^ 2 -
      p * (nrm (δ • c.z) ^ 2 + ∑ i, ∑ r, nrm (succSuccAddSmul X i r) ^ 2) ≤
      nrm (field19 (fun i => (mapPtEmbEq (elimDefZMod X (δ • c.z) i)).fn275 j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := ModP.aux38 j c (succSuccAddSmul X) OnePoint.infty
  have hη := h.zero_le29
  have hS := zero_le_nrm X.fieldEqGt
  have hf := zero_le_nrm (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : nrm X.fieldEqGt ^ 2 - 2 * η * nrm X.fieldEqGt ≤ nrm (mapPtEmbEq (elimDefZMod X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.nrm_fieldEq_sub_le i
    rw [← nrm_mapPt_eq2] at h₁
    nlinarith [zero_le_nrm (mapPtEmbEq (elimDefZMod X (δ • c.z) i)), sq_nonneg (nrm X.fieldEqGt - nrm (mapPtEmbEq (elimDefZMod X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : nrm (δ • c.z) ^ 2 ≤ (nrm (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (zero_le_nrm _) ?_ 2
    unfold nrm
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.imp2]
  have upper := pow_le_pow_left₀ (zero_le_nrm _) h.nrm_field_eq_gt 2
  have bound := mul_le_mul_of_nonneg_left h.eq_gt_absInfty_zero (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [nrm_mapPt_eq2 (elimSuccSuccInfty X _ _), elimSucc_eq_nrm_fieldEq, nrm_succSucc_eq_nrm, sum_onePoint_zMod_eq_add_one_mul] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [fn109]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end Zero6

end NSInvEqAnd
end CoreLib.ModP
