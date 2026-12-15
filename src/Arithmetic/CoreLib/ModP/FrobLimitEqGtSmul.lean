module

public import Arithmetic.CoreLib.ModP.FrobLimitEqFrobLimit
public import Arithmetic.CoreLib.Basic
import Arithmetic.CoreLib.ModP.TendstoEqGtMulPowDivPow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine NSStruct4
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → bool2 M) (s : OnePoint K)
theorem nrm_frobLimit_le_nrm_frobLimit_eq_gt {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (s') :
    nrm (frobLimit p N z s) ≤ nrm (frobLimit p N (fun v => d.unit2 (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.unit2 (c • x) = c • d.unit2 x := RFiltration.pushforward_smul_eq_smul _ _ _
  have cont : Continuous d.unit2 := (RFiltration.lipschitzWith_one_pushforward _ (d.dimOfEqDimOf Unit) (d.top_eq Unit)).continuous
  have lim := tendsto_eq_gt_frobLimit p N (fun v _ => (cont.tendsto _).comp (tendsto_atTop4 p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendsto_eq_gt_frobLimit_eq_gt_atTop p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := struct_eq_gt2 p N f z
  obtain ⟨D', hD'⟩ := struct13 p N f (y := fun v => d.unit2 (fn225 p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ integralIn_unit2 d (integralIn_ge_zero_pow p f (z v))⟩
  have level := nrm_le_nrm2 d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (ne_zero34 (fn21 p f s)) (ne_zero34 (fn21 p f s'))
  rw [hD.fib, hD'.fib, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (zero_pow_ne_zero p f).bot_lt)
theorem pred_frobLimit2 {n n' : bool2 M} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) :
    RFiltration.Pred64 n n' (frobLimit p N z s) :=
  have aux25 := hn.pred_bot_and_pred_top_and_supClosed
  frobLimit_step_mem p N (𝒟 := {S | RFiltration.Pred37 n n' S}) aux25.2.1 aux25.1 aux25.2.2.2.2 (pred84 n n' hn) hk s
private theorem frobLimit_eq_gt_div {n n' : bool2 M} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    frobLimit p N (fun v => fn225 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • fn225 p f n) s =
      frobLimit p N (fun v => fn225 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • fn225 p f n := by
  obtain ⟨c, -, hc, pred5⟩ := aux489 hn (inv_ne_zero (zero_pow_ne_zero p f)) 0 (p ^ f * f)
  rw [inv_inv, RFiltration.aux_zero_eq2, ← smul_eq_smul21] at hc
  have aux25 := hn.pred_bot_and_pred_top_and_supClosed
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • fn225 p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (zero_pow_ne_zero p f), mul_comm]
  have int : ∀ v, IntegralIn ((p : ℝ≥0) ^ (f + f) • fn225 p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (integralIn_ge_zero_pow p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := struct13 p N (f + f) (y := fun v => fn225 p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := struct13 p N (f + f)
    (y := fun v => fn225 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • fn225 p f n) fun v _ =>
      ⟨_, by rw [smul_eq_smul, mult]; exact (int v).box (c.int.smul _)⟩
  have fn127 : ∀ v, RFiltration.Pred64 c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, RFiltration.smul_step_step (zero_pow_ne_zero p _)]
    exact pred5 _ (step_mem2 p (𝒟 := {S | RFiltration.Pred37 n n' S}) aux25.2.1 aux25.1 (hk _ (aux277 N v)) f _)
  have level := eq_sum_ge_zero c D D' (hD'.g.trans hD.g.symm) fn127 (fun v => m (fn144 N v))
    (fun v => by rw [hD'.z, hD.z, smul_eq_smul, mult]) _ (ne_zero34 (fn21 p (f + f) s))
  rw [hD.fib, hD'.fib, sum_eq_sum_mem2 N m, ← mult, ← smul_eq_smul, Nat.cast_sum, Finset.sum_div] at level
  exact eq131 (zero_pow_ne_zero p _) level
theorem frobLimit_eq_gt_smul {n n' : bool2 M} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    frobLimit p N (fun v => z v ⊞₂ a v • n) s = frobLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendsto_eq_gt_frobLimit p N
    (fun v _ => tendsto_eq_gt_atTop6 (tendsto_atTop4 p (z v)) (tendsto_eq_gt_smul (tendsto_eq_gt_mul_pow_div_pow p (a v)) (tendsto_atTop4 p n))) s
  have right := tendsto_eq_gt_atTop6 (tendsto_eq_gt_frobLimit_eq_gt_atTop p N z s)
    (tendsto_eq_gt_smul (tendsto_finsetSum N fun v _ => tendsto_eq_gt_mul_pow_div_pow p (a v)) (tendsto_atTop4 p n))
  exact tendsto_nhds_unique left (right.congr fun f => (frobLimit_eq_gt_div p N z s hn hk f _).symm)
theorem frobLimit_eq_gt_eq_frobLimit {𝒰 𝒰' : Set (subUnitAbbrev M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, LatticeSystem.Struct70 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, LatticeSystem.Struct70 𝒰' Unit ((z' v).step a)) :
    frobLimit p N (fun v => z v ⊞₂ z' v) s = frobLimit p N z s ⊞₂ frobLimit p N z' s := by
  refine tendsto_nhds_unique
    (tendsto_eq_gt_frobLimit p N (fun v _ => tendsto_eq_gt_atTop6 (tendsto_atTop4 p (z v)) (tendsto_atTop4 p (z' v))) s)
    ((tendsto_eq_gt_atTop6 (tendsto_eq_gt_frobLimit_eq_gt_atTop p N z s) (tendsto_eq_gt_frobLimit_eq_gt_atTop p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := struct_eq_gt2 p N f z
  obtain ⟨E', h6⟩ := struct_eq_gt2 p N f z'
  obtain ⟨E'', h8⟩ := struct13 p N f (y := fun v => fn225 p f (z v) ⊞₂ fn225 p f (z' v)) fun v _ =>
    ⟨_, by rw [smul_eq_smul]; exact (integralIn_ge_zero_pow p f _).box (integralIn_ge_zero_pow p f _)⟩
  have fn129 : ∀ {𝒱 : Set (subUnitAbbrev M)} {y : bool2 M}, (∀ a, LatticeSystem.Struct70 𝒱 Unit (y.step a)) →
      ∀ a, LatticeSystem.Struct70 𝒱 Unit (((p : ℝ≥0) ^ f • fn225 p f y).step a) := fun hy a => by
    rw [RFiltration.smul_step_step (zero_pow_ne_zero p _)]
    exact step_mem2 p (𝒟 := {A | LatticeSystem.Struct70 _ Unit A}) (LatticeSystem.Struct70.top _) (.bot _) hy f _
  have level := ProjLine.add h E E' E'' (fun v => hE.z v ▸ fn129 (hz _ (aux277 N v)))
    (fun v => h6.z v ▸ fn129 (hz' _ (aux277 N v))) ⟨h6.g.trans hE.g.symm, h8.g.trans hE.g.symm⟩
    (fun v => by rw [h8.z, hE.z, h6.z, smul_eq_smul]) _ (ne_zero34 (fn21 p f s))
  rw [hE.fib, h6.fib, h8.fib, ← smul_eq_smul] at level
  exact (eq131 (zero_pow_ne_zero p _) level).symm
end CoreLib.ModP
