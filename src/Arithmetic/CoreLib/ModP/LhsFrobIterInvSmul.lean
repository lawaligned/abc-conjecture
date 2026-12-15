module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef
public import Arithmetic.CoreLib.ProjLine.LawOnEqLawOn
public import Arithmetic.CoreLib.ModP.CurveReduction
public import Arithmetic.CoreLib.ModP.SumEqInftyAdd
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSAddEq
open MetricCone ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem inner__frobLimit_eq_sum {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : RFiltration.Opposite n n')
    (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (s : OnePoint K) : inner_ (frobLimit p N z s) n' = ∑ v ∈ N, inner_ (z v) n' := by
  have sum : ∑ v ∈ N, inner_ (z v) n + ∑ v ∈ N, inner_ (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v fn94 => (hn.eq_pred_iff _).1 (hk v fn94)
  linarith [sum_mem_inner__le2 p N z s n, sum_mem_inner__le2 p N z s n', hn.inner__inner__le (frobLimit p N z s)]

theorem nrm_frobLimit_smul_pow {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : RFiltration.Opposite n n')
    (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    nrm (frobLimit p N z s ⊞₂ a • n') ^ 2 = nrm (frobLimit p N z s' ⊞₂ a • n') ^ 2 := by
  rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__frobLimit_eq_sum hn hk, inner__frobLimit_eq_sum hn hk,
    nrm_frobLimit_eq_nrm_frobLimit p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem continuous_eq_gt_nrm {X : Type*} [MetricSpace X] [MetricCone X] : Continuous fun x : X => nrm x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem eq_gt_zero (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => zero7 p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (leInner_zero2 p N z').dist_le4 (leInner_zero2 p N z)) ?_
  simpa using lim.tendsto z

theorem continuous_eq_gt3 (s : OnePoint K) : Continuous fun ξ : CurveReduction p M => ξ.eq20 s :=
  (LipschitzWith.mk_one fun ξ η => DefEqEq.dist2 ξ η s).continuous

theorem continuous_curveReduction_eq_gt (f : ℕ) (s : OnePoint K) (c : OppositePair M) : Continuous fun ξ : CurveReduction p M => ξ.fn275 f s c :=
  (LipschitzWith.mk_one fun ξ η => DefEqEq.dist_le_dist6 ξ η f s c).continuous

theorem eq_gt_frobLimit (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => frobLimit p N z s := by
  simp only [← zero_eq_frobLimit]
  exact (continuous_eq_gt3 s).comp (eq_gt_zero N)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuous_eq_gt_invFun [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => invFunPtEmbVariable p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]

def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, nrm (zero7 p (mapPtEmbDef p K) (invFunEqGt z₀ z j)) ^ 2 + ∑ a, ∑ b, nrm (zero7 p (mapPtEmbDef p K) (invFunEqGtElimInfty z a b)) ^ 2 -
    p * (nrm z₀ ^ 2 + ∑ j, ∑ a, nrm (z j a) ^ 2)

def mapPtInvFunFrobIter (f : ℕ) (c : OppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (zero7 p (mapPtEmbDef p K) (invFunEqGt (((Struct34.frobIter K p).Q f)⁻¹ • c.z) z j)).fn275 f OnePoint.infty c

def rhs (f : ℕ) (c : OppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  nrm (frobLimit p (mapPtEmbDef p K) (invFunPtEmbVariable p (mapPtInvFunFrobIter f c z)) s ⊞₂ (p : ℝ≥0) • ((Struct34.frobIter K p).Q f)⁻¹ • c.z') ^ 2

theorem eq_gt_zero_mapPt (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => zero7 p (mapPtEmbDef p K) (invFunEqGt z₀ z j) :=
  (eq_gt_zero _).comp (continuous_eq_gt_invFun fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem eq_gt_zero_mapPt_of_continuous_onePoint (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => zero7 p (mapPtEmbDef p K) (invFunEqGtElimInfty z a b) :=
  (eq_gt_zero _).comp (continuous_eq_gt_invFun fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem continuous_lhs_eq (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_eq_gt_nrm.comp (eq_gt_zero_mapPt z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_eq_gt_nrm.comp (eq_gt_zero_mapPt_of_continuous_onePoint a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      continuous_eq_gt_nrm.comp (continuous_apply_apply j a))))

theorem continuous_rhs_eq (f : ℕ) (c : OppositePair M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => frobLimit p (mapPtEmbDef p K) (invFunPtEmbVariable p (mapPtInvFunFrobIter f c z)) s := (eq_gt_frobLimit _ s).comp
    (continuous_eq_gt_invFun fun j => (continuous_curveReduction_eq_gt f _ c).comp (eq_gt_zero_mapPt _ j))
  have box := continuous_eq_gt_one.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((Struct34.frobIter K p).Q f)⁻¹ • c.z')))
  exact continuous_eq_gt_nrm.comp box

theorem rhs_eq_rhs (f : ℕ) (c : OppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact nrm_frobLimit_smul_pow c.opposite2 (fun v _ => DefEqEq.pred89 _ f _ c) _ s s'

section StepEqStep
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IntegralIn (y t) R) (e : ℕ)
include hy

theorem frobLimit_eq_gt_inv (s : OnePoint K) : frobLimit p (mapPtEmbDef p K) (invFunPtEmbVariable p fun t => ((Struct34.frobIter K p).Q e)⁻¹ • y t) s =
    ((Struct34.frobIter K p).Q e)⁻¹ • eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p y) R (fn21 p e s) := by
  have hQ : (Struct34.frobIter K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((Struct34.frobIter K p).zero_lt26 e).ne'
  have fr := frobLimit_map_ptEmb_eq p (invFunPtEmbVariable p fun t => ((Struct34.frobIter K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, invFunPtEmbVariable, smul_inv_smul₀ ne] at fr
  rw [← frobLimit_eq_eqPt p _ (invFunPtEmbVariable p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem zero_mapPt_invFun_eq : zero7 p (mapPtEmbDef p K) (invFunPtEmbVariable p fun t => ((Struct34.frobIter K p).Q e)⁻¹ • y t) =
    ((Struct34.frobIter K p).Q e)⁻¹ • (eqPtMatrixSymm (mapPtEmbDef p K) (invFunPtEmbVariable p y) R).eqGtTheoremPred.projLineCoreLib (Struct34.frobIter K p) e :=
  DefEqEq.eq454 _ _ fun s => by rw [zero_eq_frobLimit, frobLimit_eq_gt_inv hy, DefEqEq.smul_eq_smul38]; rfl

theorem nrm_zero_mapPt_invFun : nrm (zero7 p (mapPtEmbDef p K) (invFunPtEmbVariable p fun t => ((Struct34.frobIter K p).Q e)⁻¹ • y t)) =
    ((Struct34.frobIter K p).Q e)⁻¹ * nrm (eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p y) R OnePoint.infty) := by
  rw [nrm_zero_eq_nrm p _ _ OnePoint.infty, frobLimit_eq_gt_inv hy, nrm_smul_eq_mul_nrm]
  rfl
end StepEqStep

omit [Algebra (ZMod p) K] in
theorem add_eq8 {Λ : Struct34 K} (ξ : DefEqEq Λ M) (f : ℕ) (s : OnePoint K) (c : OppositePair M) (i : ℕ) (c' : OppositePair M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.fn275 (f + i) s c' = ξ.fn275 f s c := by
  induction i generalizing c' with
  | zero => exact ξ.eq542 f s c c' 0 (by simpa [Struct34.Q] using hz) (by simpa [Struct34.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, Struct34.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.add_one_smul_eq (f + i)]
    refine ξ.eq542 _ s _ c' 0 ?_ ?_
    · simpa [OppositePair.smul, step] using hz
    · simpa [OppositePair.smul, step] using hz'

section Plane2
variable {f i : ℕ} {c : OppositePair M} {P : Plane2 p M} (hz : P.c.z = (Struct34.frobIter K p).Q i • c.z)
  (hz' : P.c.z' = (Struct34.frobIter K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem inv_smul_eq (f i : ℕ) (x : M.F) :
    ((Struct34.frobIter K p).Q f)⁻¹ • x = ((Struct34.frobIter K p).Q (f + i))⁻¹ • (Struct34.frobIter K p).Q i • x := by
  rw [smul_smul, show (Struct34.frobIter K p).Q (f + i) = (Struct34.frobIter K p).Q f * (Struct34.frobIter K p).Q i by
    simp [Struct34.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((Struct34.frobIter K p).zero_lt26 i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem invFun_smul_eq_gt (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    invFunEqGt (t • z₀) (fun j a => t • z j a) j = invFunPtEmbVariable p fun u => t • u.elim z₀ (z j) :=
  congrArg (invFunPtEmbVariable p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem invFun_eq_gt_smul (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    invFunEqGtElimInfty (fun j a => t • z j a) a b = invFunPtEmbVariable p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (invFunPtEmbVariable p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem integralIn_elim (P : Plane2 p M) (j t : OnePoint (ZMod p)) : IntegralIn (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem lhs_frobIter_inv_smul_eq_gt_frobIter : lhs (((Struct34.frobIter K p).Q f)⁻¹ • c.z) (fun j a => ((Struct34.frobIter K p).Q (f + i))⁻¹ • P.z j a) =
    (((Struct34.frobIter K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, nrm (P.mapPtInvFunInfty j) ^ 2 + ∑ a, ∑ b, nrm (P.mapPtInvFunInftyDefOnePoint a b) ^ 2 -
      p * (nrm P.c.z ^ 2 + ∑ j, ∑ a, nrm (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (nrm <| zero7 p (mapPtEmbDef p K) ·) (invFun_smul_eq_gt _ P.c.z P.z j)).trans
    (nrm_zero_mapPt_invFun (integralIn_elim P j) (f + i))
  have off := fun a b => (congrArg (nrm <| zero7 p (mapPtEmbDef p K) ·) (invFun_eq_gt_smul _ P.z a b)).trans
    (nrm_zero_mapPt_invFun (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [inv_smul_eq f i, ← hz, lhs]
  simp only [star, off, nrm_smul_eq_mul_nrm, mul_pow, ← Finset.mul_sum, Plane2.mapPtInvFunInfty, Plane2.mapPtInvFunInftyDefOnePoint]
  simp only [invFunEqGt, invFunEqGtElimInfty, NNReal.coe_inv]
  ring

include hz hz' in
theorem mapPt_eq_gt_frobIter (j : OnePoint (ZMod p)) : mapPtInvFunFrobIter f c (fun j a => ((Struct34.frobIter K p).Q (f + i))⁻¹ • P.z j a) j =
    ((Struct34.frobIter K p).Q (f + i))⁻¹ • P.H j := by
  rw [mapPtInvFunFrobIter, inv_smul_eq f i, ← hz, invFun_smul_eq_gt, zero_mapPt_invFun_eq (integralIn_elim P j), DefEqEq.smul_eq_smul41,
    ← add_eq8 _ f _ c i P.c hz hz', Struct21.projLine_eq_ptMatrix_one_ne_zero]
  rfl

include hz hz' in
theorem rhs_eq_gt_frobIter (hH : ∀ j, IntegralIn (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((Struct34.frobIter K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((Struct34.frobIter K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * nrm P.fn151 ^ 2 := by
  rw [rhs, funext (mapPt_eq_gt_frobIter hz hz'), frobLimit_eq_gt_inv hH, inv_smul_eq f i, ← hz', smul_comm, ← smul_eq_smul, nrm_smul_eq_mul_nrm, mul_pow]
  rfl
end Plane2

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_eq_gt13 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((Struct34.frobIter K p).Q (f + i))⁻¹ •
    fn54 (p ^ (f + i) * (A + i)) ((Struct34.frobIter K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.aux11 (A + i : ℕ))) atTop (𝓝 0) :=
    (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have fn130 : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.totalOf) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.totalOf
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using fn130.add clip))
  have ne := ((Struct34.frobIter K p).zero_lt26 (f + i)).ne'
  have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos ((Struct34.frobIter K p).Q (f + i) • x.aux11 (A + i : ℕ))
  refine (dist_triangle _ (x.aux11 (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [fn54, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (Struct34.frobIter K p).Q (f + i) from rfl, RFiltration.smul_aux_mul_eq ne,
    ← inv_smul_smul₀ ne (x.aux11 (A + i : ℕ)), MetricCone.dist_smul_eq_mul_dist, inv_smul_smul₀ ne, dist_comm]
  simp only [Struct34.Q, Struct34.frobIter, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

def approx (f : ℕ) (c : OppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : Plane2 p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).opposite2,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := fn54 (p ^ (f + i) * (c.R + i)) ((Struct34.frobIter K p).Q (f + i) • z j a)
  int _ _ := integralIn10 _ _

theorem lhs_frobIter_inv_smul (count : ∀ P : Plane2 p M, ∑ j, nrm (P.mapPtInvFunInfty j) ^ 2 + ∑ a, ∑ b, nrm (P.mapPtInvFunInftyDefOnePoint a b) ^ 2 -
      p * (nrm P.c.z ^ 2 + ∑ j, ∑ a, nrm (P.z j a) ^ 2) ≤ nrm P.fn151 ^ 2)
    (hH : ∀ (P : Plane2 p M) j, IntegralIn (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : OppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((Struct34.frobIter K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have lim : Tendsto (fun i j a => ((Struct34.frobIter K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_eq_gt13 f c.R (z j a)
  rw [rhs_eq_rhs f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((continuous_lhs_eq _).tendsto z).comp lim)
    (((continuous_rhs_eq f c _).tendsto z).comp lim) fun i => ?_
  refine ((lhs_frobIter_inv_smul_eq_gt_frobIter (P := approx f c z i) rfl).trans_le ?_).trans_eq (rhs_eq_gt_frobIter rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end NSAddEq
end CoreLib.ModP
