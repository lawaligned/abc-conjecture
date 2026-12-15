module

public import Arithmetic.CoreLib.ModP.WindowInd
public import Arithmetic.CoreLib.ModP.EqvIsUniformImp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime]

abbrev ModPSystem (p : ℕ) [Fact p.Prime] := FieldSystem (AlgebraicClosure (ZMod p))

namespace NSEq16
variable {M : FinSystem.{0} (Fbar p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem invFun_ptEmb_eq_fbar_ptEmb_eq (v : OnePoint (ZMod p)) : Function.invFun (ptEmb (K := Fbar p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v

theorem dist_eqGt_le_sum (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (eqGtEq5 p N z s) (eqGtEq5 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [eqGtEq5, Finset.sum_map, invFun_ptEmb_eq_fbar_ptEmb_eq] using dist_frobLimit_le_sum_mem_dist p (N.map (ptEmb p))
    (fun v => z (Function.invFun (ptEmb p) v)) (fun v => z' (Function.invFun (ptEmb p) v)) (ptEmb p s)

theorem eqGt_eq_eqGt8 (h : ∀ v ∈ N, z v = z' v) (s) : eqGtEq5 p N z s = eqGtEq5 p N z' s :=
  dist_le_zero.1 ((dist_eqGt_le_sum N z z' s).trans_eq (Finset.sum_eq_zero fun v fn94 => by rw [h v fn94, dist_self]))

theorem eqGt_eq_gt_eq_eqGt {n n' : M.F} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (c : ℝ≥0) (s) :
    eqGtEq5 p N (fun v => z v ⊞₂ c • n) s = eqGtEq5 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have pred5 : ∀ v ∈ N.map (ptEmb (K := Fbar p) p), RFiltration.Pred64 n n' (z (Function.invFun (ptEmb p) v)) := fun v fn94 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 fn94
    rw [invFun_ptEmb_eq_fbar_ptEmb_eq]
    exact hk u hu
  simpa only [eqGtEq5, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    frobLimit_eq_gt_smul p _ _ (ptEmb p s) hn pred5 fun _ => c
end NSEq16
open NSEq16

variable {W : ModPSystem p}
theorem smul_eqGt_eq_eqGt_eq_gt_smul (g : Ren) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • eqGtEq5 p N z s = eqGtEq5 p N (fun v => g • z v) s :=
  (frobLimit_eq_gt_eq2 p _ _ _ (W.act.hom g) (W.fintypeSubDimOf g Unit)).symm
theorem coneClosed_abs_mem_smul (S : Set Ren) : ConeClosedIsClosed {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(zeroZero_abs_mem_smul S).1, (zeroZero_abs_mem_smul S).2, fun N z s hz g hg => by
    rw [smul_eqGt_eq_eqGt_eq_gt_smul]
    exact eqGt_eq_eqGt8 N (fun v fn94 => hz v fn94 g hg) s⟩
theorem coneClosed_abs_dependsOnRV {Γ : Type} (Z : Omega → Γ) : ConeClosedIsClosed {y : W.M.F | DependsOnRV Z y} := coneClosed_abs_mem_smul {g | permute g Z = Z}
theorem eqGt_eq_gt_smul_ofRV_eq_eqGt [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : Omega → Γ} {Z : Omega → Δ} (hT : IsUniform T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, DependsOnRV Z (y v)) (c : ℝ≥0) (s) :
    eqGtEq5 p N (fun v => y v ⊞₂ c • ofRV W T) s = eqGtEq5 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • ofRV W T := by
  obtain ⟨B, hB, eqGt5⟩ := hT.aux426 h
  rw [← hB.top]
  exact eqGt_eq_gt_eq_eqGt N B.opposite2 (fun v fn94 => Struct4.pred58 ((hy v fn94).offPart eqGt5)) c s

theorem NSEq16.zeroMem_abs_tendsto_eq (g : ℕ → Ren) :
    ZeroMemSmul {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, smul_zero_eq_zero3] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, smulEqSmul, Function.comp_def] using
      (continuous_eq_gt_one.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, imp2⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v fn94 => tendsto_iff_dist_tendsto_zero.1 (h v fn94)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [smul_eqGt_eq_eqGt_eq_gt_smul]
    exact dist_eqGt_le_sum N _ _ s

namespace FinSystemZeroFbarMassTotalOf
variable (B : FinSystemZeroFbarMassTotalOf p W.M) (g : Ren)
theorem dimOf_eq_comp_app (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    FinSystem.dimOf (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FinSystem.dimOf S := (W.fintypeSubDimOf g ι _).trans (B.dimOf ι S)
def move : FinSystemZeroFbarMassTotalOf p W.M := { B with φ := (W.act.hom g).comp B.φ, dimOf := B.dimOf_eq_comp_app g }
theorem move_eq2 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (smul_zero_eq_zero3 g).symm]
theorem move_eq_smul2 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (smul_zero_eq_zero3 g).symm]
end FinSystemZeroFbarMassTotalOf

end CoreLib.ModP
