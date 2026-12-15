module

public import Arithmetic.CoreLib.ModP.NrmStarOne
import Arithmetic.CoreLib.ModP.NrmEqZero
import Arithmetic.CoreLib.ModP.ZeroZModOnePointZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSNeImpNe
open MetricCone Convexity ProjLine VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X P L : VecImpCovec a}

private abbrev fn6 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (ptEmb p)
private abbrev fn225 (X : VecImpCovec a) (v : OnePoint K) : M.F := X.fn203 (Function.invFun (ptEmb p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem ptEmb_mem (s : OnePoint (ZMod p)) : ptEmb p s ∈ fn6 K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem card_eq2 : ((fn6 K p).card : ℝ) = p + 1 := by rw [map_ptEmb_eq_card, Nat.cast_succ]
private theorem eq_nrm_zero (X : VecImpCovec a) : X.S = nrm (zero7 p (fn6 K p) (fn225 X)) := by rw [eq427, eq_nrm_zero_map]

private theorem finNrm (h : L.NrmStarOne) :
    ∃ w : CurveReduction p M, FinNrmEq (fn6 K p) (fn225 L) (nrm (L.fn203 OnePoint.infty)) w := by
  have star : MemNeImp (fn6 K p) (fn225 L) (nrm (L.fn203 OnePoint.infty)) := by
    refine ⟨fun u hu v fn94 ne => L.opposite13 ?_, fun _ _ => L.nrm_eq_nrm10 _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 fn94
    rw [invFun_ptEmb_eq_fbar_ptEmb_eq, invFun_ptEmb_eq_fbar_ptEmb_eq]
    exact fun e => ne (congrArg _ e)
  refine star.finNrm ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [map_ptEmb_eq_card]
    omega
  · rw [← eq_nrm_zero, (nrmStar_iff_eq_sub L).1 h, card_eq2]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.totalOf = 1)
include hM
private theorem nrmEq_eq_gt_div (h : CompatEqSection X P) : ∃ (d : ℝ) (φ : CurveReduction p M),
    NrmEqZero (fn6 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • fn225 P v) (fn225 X) d φ := by
  have nrmZeroEq := h.field124.div_ge_zero_add hM
  rw [eq_nrm_zero] at nrmZeroEq
  simp only [← smul_eq_smul29]
  refine ⟨_, nrmEq (by simp [card_onePoint_zMod_eq_add_one]) nrmZeroEq (fun _ _ => dist_eq_dist14 _ _ _ OnePoint.infty) ?_⟩
  have h₂ := MetricCone.dist_smul_eq_mul_dist ((p : ℝ≥0) + 1) (X.fn203 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.fn203 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← eq_nrm_zero, h.eq, field32, h₂, card_eq2, smul_eq_smul29, dist_comm]

theorem sub_inner__le_sub (h : CompatEqSection X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -inner_ (X.fn203 u) (P.fn203 s ⊞₂ X.fn203 t) ≤ (eq63 P X - eq63 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := nrmEq_eq_gt_div hM h
  obtain ⟨w, hw⟩ := finNrm h.field124
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.aux33 hw (fun _ _ => P.nrm_eq_nrm10 _ _) (fun _ _ => X.nrm_pow_eq_nrm_pow_div _)
    (fun _ _ => h.compat.symm.inner__eq_div2 _) (by rw [card_eq2]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (ptEmb_mem s) (ptEmb_mem t) (ptEmb_mem u)
    ((ptEmb p).injective.ne hst)
  simp only [fn225, invFun_ptEmb_eq_fbar_ptEmb_eq] at key
  rw [eq63, eq63, inner__eq_nrm_pow2]
  linarith

theorem sub_inner__le_sub_div (h : CompatEqSection X ((p : ℝ≥0) • L)) (hc : ZeroAndZero L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -inner_ (L.fn203 u) (X.fn203 s ⊞₂ L.fn203 t) ≤ (eq63 X L - eq63 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := nrmEq_eq_gt_div hM h
  obtain ⟨w, hw⟩ := finNrm ((ge_zero_smul_nrmStar hM).1 h.field124)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [smul_eq_smul29, ← mul_smul] at hφ
  have key := hφ.one19 hw (fun _ _ => L.nrm_eq_nrm10 _ _) (fun _ _ => X.nrm_pow_eq_nrm_pow_div _)
    (fun _ _ => hc.inner__eq_div2 _) (by rw [card_eq2]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (ptEmb_mem s) (ptEmb_mem t) (ptEmb_mem u)
    ((ptEmb p).injective.ne hst)
  simp only [fn225, invFun_ptEmb_eq_fbar_ptEmb_eq] at key
  rw [nrm_pow_eq_nrm_pow_div] at key
  rw [eq63, eq63, inner__eq_nrm_pow2, inner__eq_inner_ (X.f 0)]
  linarith

end CoreLib.ModP.NSNeImpNe
