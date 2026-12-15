module

public import Arithmetic.CoreLib.ModP.EqPtPointOfVariable

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIffMem
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

section Struct36
variable (Λ : Struct34 K)

theorem ne_zero24 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.zero_lt26 f).ne'
theorem add_eq_mul (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [Struct34.Q, pow_add, mul_comm]
theorem smul_inv_smul_eq (f : ℕ) (x : bool2 M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (ne_zero24 Λ f), one_smul]
theorem inv_smul_eq (f : ℕ) (x : bool2 M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (ne_zero24 Λ f), one_smul]

theorem add_eq11 (f e : ℕ) (s : OnePoint K) : Λ.fn21 (f + e) s = Λ.fn21 f (Λ.fn21 e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem add_eq17 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.fn21 (f + e) s) = Λ.fn21 f s := by
  rw [add_comm, add_eq11, Λ.eq196]

def injectiveDefEq (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.fn21 f, Function.LeftInverse.injective (Λ.eq196 f)⟩

def fn225 (f : ℕ) (x : bool2 M) : bool2 M := (Λ.Q f)⁻¹ • fn54 (f * Λ.q ^ f) (Λ.Q f • x)

def Pred59 (f : ℕ) (w : Fin k → bool2 M) (R : ℕ) : Prop := ∀ v, IntegralIn (Λ.Q f • w v) R

theorem pred_eq_gt_mul_pow (f : ℕ) (y : Fin k → bool2 M) : Pred59 Λ f (fun v => fn225 Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [fn225, smul_inv_smul_eq]
  exact integralIn10 _ _

variable {Λ} in
theorem Pred59.lift {f R : ℕ} {w : Fin k → bool2 M} (h : Pred59 Λ f w R) (e : ℕ) : Pred59 Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [add_eq_mul, mul_smul]
    exact (h v).smul _

theorem dist_le_sqrt_totalOf_div_add_dist (f : ℕ) (x : bool2 M) : dist x (fn225 Λ f x) ≤ √M.totalOf / Λ.Q f + dist x (x.aux11 f) := by
  have clip : (Λ.Q f • x).aux11 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.aux11 f := by
    rw [← RFiltration.smul_aux_mul_eq (ne_zero24 Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.aux11 f) (fn225 Λ f x) ≤ √M.totalOf / Λ.Q f := by
    rw [← inv_smul_eq Λ f (x.aux11 f), fn225, MetricCone.dist_smul_eq_mul_dist, fn54, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((RFiltration.dist_aux_le_mul_sqrt_totalOf one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.aux11 f) (fn225 Λ f x)]

variable [Infinite K]

def eq41 (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → bool2 M) (R : ℕ) (s : OnePoint K) : bool2 M :=
  (Λ.Q f)⁻¹ • eqPtPointOfVariable (nd.trans (injectiveDefEq Λ f)) (fun v => Λ.Q f • w v) R (Λ.fn21 f s)

def mulPowTheoremFinOnePoint (nd : Fin k ↪ OnePoint K) (y : Fin k → bool2 M) (s : OnePoint K) (f : ℕ) : bool2 M :=
  eq41 Λ f nd y (f * Λ.q ^ f) s

theorem mulPow_eq_gt_mul (nd : Fin k ↪ OnePoint K) (y : Fin k → bool2 M) (s : OnePoint K) (f : ℕ) :
    mulPowTheoremFinOnePoint Λ nd y s f = eq41 Λ f nd (fun v => fn225 Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [mulPowTheoremFinOnePoint, eq41, eq41, eqPtPointOfVariable, pointOf_eq_eqPt _ _ _ _ _ (eqPt_mulSum_pointOf_eq _ _ _) fun v => ?_]
  rw [fn225, smul_inv_smul_eq, (integralIn10 _ _).fn54]
  rfl

variable {Λ} in
theorem dist_le_sum_dist2 {f R R' : ℕ} {w w' : Fin k → bool2 M} (h : Pred59 Λ f w R) (h' : Pred59 Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (eq41 Λ f nd w R s) (eq41 Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [eq41, eq41, MetricCone.dist_smul_eq_mul_dist]
  refine (mul_le_mul_of_nonneg_left (dist_eqPt_le_sum ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).fn54, (h' v).fn54, ← MetricCone.dist_smul_eq_mul_dist, inv_smul_eq, inv_smul_eq]
end Struct36

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Struct34.frobIter K p

omit [Infinite K] in
theorem eq_ge_zero_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem tendsto_eq_gt_atTop4 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [eq_ge_zero_pow, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_atTop4 (x : bool2 M) : Tendsto (fun f => fn225 Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (dist_le_sqrt_totalOf_div_add_dist Λ f x)) ?_)
  simpa using ((tendsto_eq_gt_atTop4 (K := K) p).const_div_atTop √M.totalOf).add (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → bool2 M) (s : OnePoint K)
variable {p}

theorem add_pow_mul_eq2 {f R : ℕ} {w : Fin k → bool2 M} (h : Pred59 Λ f w R) (e : ℕ) :
    eq41 Λ (f + e) nd w (p ^ e * R) s = eq41 Λ f nd w R s := by
  rw [eq41, eq41, eqPt_eq_ge_zero (nd.trans (injectiveDefEq Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (arg21 := nd.trans (injectiveDefEq Λ (f + e))) (fun v => (add_eq17 Λ f e _).symm) fun v => ?_, add_eq17,
    ← eq_ge_zero_pow (K := K), add_eq_mul, mul_inv_rev, mul_smul, inv_smul_eq]
  rw [(h v).fn54, ← eq_ge_zero_pow (K := K), ← mul_smul, ← add_eq_mul]
  exact (h.lift e v).fn54

theorem dist_le_sum_dist3 {f f' R R' : ℕ} {w w' : Fin k → bool2 M} (h : Pred59 Λ f w R) (h' : Pred59 Λ f' w' R') :
    dist (eq41 Λ f nd w R s) (eq41 Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← add_pow_mul_eq2 nd s h f', ← add_pow_mul_eq2 nd s h' f, add_comm f' f]
  exact dist_le_sum_dist2 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_mulPow_le_sum (f f' : ℕ) :
    dist (mulPowTheoremFinOnePoint Λ nd y s f) (mulPowTheoremFinOnePoint Λ nd y' s f') ≤ ∑ v, dist (fn225 Λ f (y v)) (fn225 Λ f' (y' v)) := by
  rw [mulPow_eq_gt_mul, mulPow_eq_gt_mul]
  exact dist_le_sum_dist3 nd s (pred_eq_gt_mul_pow Λ f y) (pred_eq_gt_mul_pow Λ f' y')

theorem cauchySeq_mulPow : CauchySeq (mulPowTheoremFinOnePoint Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_mulPow_le_sum nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendsto_atTop4 p (y v)).comp tendsto_fst).dist ((tendsto_atTop4 p (y v)).comp tendsto_snd)

variable (p) in
def nonemptyEqZero : bool2 M :=
  haveI : Nonempty (bool2 M) := ⟨0⟩
  limUnder atTop (mulPowTheoremFinOnePoint Λ nd y s)

variable (p) in
theorem tendsto_mulPow_atTop_nonemptyEq : Tendsto (mulPowTheoremFinOnePoint Λ nd y s) atTop (𝓝 (nonemptyEqZero p nd y s)) :=
  haveI := RFiltration.completeSpace2 (L := subUnitAbbrev M)
  (cauchySeq_mulPow nd y s).tendsto_limUnder

theorem dist_nonemptyEq_le_sum {f R : ℕ} {w : Fin k → bool2 M} (h : Pred59 Λ f w R) :
    dist (nonemptyEqZero p nd y s) (eq41 Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendsto_mulPow_atTop_nonemptyEq p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_atTop4 p (y v)).dist tendsto_const_nhds) fun n => by
      rw [mulPow_eq_gt_mul]
      exact dist_le_sum_dist3 nd s (pred_eq_gt_mul_pow Λ n y) h

theorem nonemptyEq_eq {f R : ℕ} {w : Fin k → bool2 M} (h : Pred59 Λ f w R) : nonemptyEqZero p nd w s = eq41 Λ f nd w R s :=
  dist_le_zero.1 (by simpa using dist_nonemptyEq_le_sum nd w s h)

variable (p)

theorem dist_nonemptyEq_le_sum_dist : dist (nonemptyEqZero p nd y s) (nonemptyEqZero p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_mulPow_atTop_nonemptyEq p nd y s).dist (tendsto_mulPow_atTop_nonemptyEq p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_atTop4 p (y v)).dist (tendsto_atTop4 p (y' v))) fun n =>
      dist_mulPow_le_sum nd y y' s n n

theorem tendsto_eq_gt_nonemptyEq {α : Type*} {l : Filter α} {w : α → Fin k → bool2 M} {y : Fin k → bool2 M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => nonemptyEqZero p nd (w n) s) l (𝓝 (nonemptyEqZero p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_nonemptyEq_le_sum_dist p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end CoreLib.ModP.NSMemIffMem
