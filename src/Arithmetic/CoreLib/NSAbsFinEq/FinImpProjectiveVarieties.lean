module

public import Arithmetic.CoreLib.NSAbsFinEq.Defs
import Arithmetic.CoreLib.NSAbsFinEq.InnerEqSumFin
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.NSAbsFinEq.UpdateEqGtAddZMod
import Arithmetic.CoreLib.NSAbsFinEq.MulNrmPowSub

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone NSStruct3
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
structure FinImpProjectiveVarieties {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → impOmegaImp) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarieties
  eqZeroImpEqOne : ∀ v, N v = 0 → g v = 1
  eqFilterSmulUpdate : ∀ v δ, R.EqFilterEqGtRealAbs (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : impTheoremOmega) • Z γ) δ)
  imp7 : ℕ → S.A.M.F
  rep : S.Struct41 imp7 (S.aux11 a (S.K Z w)).1
  ht : S.ht imp7 ≤ S.D (S.K Z w)
  E : ℕ → GlobalSystem.Data2FinImpMatrixFin S.A k
  field40 : ∀ i v, (E i).field40 v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • imp7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  eq69 : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem aux74 (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjectiveVarieties, (u = 0 → g = 1) ∧
      ∀ δ, R.EqFilterEqGtRealAbs (g • Z δ) (Function.update Z α (Z α + (fun _ => u : impTheoremOmega) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_eq : Z α + (fun _ => u : impTheoremOmega) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_eq, Function.update_eq_self, one_smul]
    exact .aux37 _
  · have small : R.Pred2 (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (eqGt5.pred16 γ).fn45.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_gt_atTop 0] with i hi tendstoAtTop
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ tendstoAtTop, ← Real.exp_log tendstoAtTop, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨locAnd, law⟩ := UltrafilterFilterLeAtTopImp.locAnd_update_eq_gt eqGt5 α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ h6.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UltrafilterFilterLeAtTopImp.eqFilter_smul eqGt5.1 locAnd.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem nonempty_finImp (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.FinImpProjectiveVarieties Z α γ w k N a) := by
  choose g eqZeroImpEqOne eqFilterSmulUpdate using fun v => aux74 eqGt5 h6 hz (N v)
  obtain ⟨y, rep, least⟩ := S.struct_one_and_eq (S.K Z w)
  obtain ⟨imp7, h9, height, -, fn225⟩ := rep.aux11 a
  let D : ℕ → ProjLine.Data2 S.A.M k := fun i =>
    { g := fun v => castMat ℚ (fn144 (N v))
      det := fun v => by simp [castMat, Matrix.det_fin_two]
      field16 := fun v v' h => by simpa [castMat] using hN.ne h.symm
      z := fun v => g v i • imp7 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => NSAbsDivLam.integralIn_eqEq (fn225 i) (g v i) }
  let E : ℕ → GlobalSystem.Data2FinImpMatrixFin S.A k := fun i =>
    { D i with
      field40 := fun v => fn144 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (h9.1.fin i).eqEq9 (g v i)
      H := Finset.univ.sup fun v => supEqGtOneNatAbs (fn144 (N v))
      bound := fun v => Finset.le_sup (f := fun v => supEqGtOneNatAbs (fn144 (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, eqZeroImpEqOne, eqFilterSmulUpdate, imp7, h9, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace FinImpProjectiveVarieties
variable {S} (F : S.FinImpProjectiveVarieties Z α γ w k N a)

private theorem struct_eq_gt_smul (v : Fin k) : S.Struct41 (fun i => (F.E i).z v) (F.g v • S.aux11 a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.eqEq9 (F.g v)).1

private theorem fn127 : Struct36 S F.E N F.H (k * (2 * a + 1)) where
  field40 := F.field40
  adm v := (F.struct_eq_gt_smul v).1
  range := (mul_le_one_mul S (2 * a)).mono fun i hi => by
    simp only [ProjLine.Data2.eq_add, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  eq69 := F.eq69

private theorem def_smul_updateEq (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ) {E} (hE : R.IsUniformEqGtAnd Z E) (v : Fin k) :
    S.Def3 (F.g v • S.K Z w) (updateEqGtAddZMod S E α γ w (N v)) := by
  rw [S.field162 Z _ w fun δ => ⟨_, eqGt5.pred16 δ⟩]
  exact S.def_eq_gt (fun δ => ⟨_, (eqGt5.smul (F.g v)).pred16 δ⟩)
    ((isUniform_update_add_eq hE h6 (N v)).isUniform5 fun δ => (F.eqFilterSmulUpdate v δ).symm) w

private theorem tendsto_eq_gt_sum_dist_pushforwardEq_one (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ) {E} (hE : R.IsUniformEqGtAnd Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.pushforwardEqRes p.2 ((F.E p.1).z v)) (updateEqGtAddZMod S E α γ w (N v) p)) / S.lam p.1) R.comapEqGtOneDef
      (𝓝 (k * dist (S.K Z w) (S.aux11 a (S.K Z w)))) := by
  have h8 : ∀ v, Tendsto (fun p => dist (S.A.pushforwardEqRes p.2 ((F.E p.1).z v)) (updateEqGtAddZMod S E α γ w (N v) p) / S.lam p.1)
      R.comapEqGtOneDef (𝓝 (dist (S.K Z w) (S.aux11 a (S.K Z w)))) := fun v =>
    ((S.eq27.dist_smul_eq_dist2 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (def_eq_gt_pushforwardEq (F.struct_eq_gt_smul v)).tendsto_eq_gt_dist2 (F.def_smul_updateEq eqGt5 h6 hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => h8 v

private theorem tendsto_primes_eq_gt_sum_nrm_pushforwardEq : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, MetricCone.nrm (S.A.pushforwardEqRes p.2 ((F.E p.1).z v))) / S.lam p.1) R.comapEqGtOneDef (𝓝 (k * nrm (S.aux11 a (S.K Z w)))) := by
  have h8 : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => MetricCone.nrm (S.A.pushforwardEqRes p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.comapEqGtOneDef (𝓝 (nrm (S.aux11 a (S.K Z w)))) := fun v => by
    rw [nrm, ← S.eq27.dist_smul_eq_dist2 (F.g v), S.eq27.smul_zero_eq_zero3]
    exact (def_eq_gt_pushforwardEq (F.struct_eq_gt_smul v)).tendsto_eq_gt_nrm2
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => h8 v
end FinImpProjectiveVarieties

theorem aux271 (hn : 0 < R.n) (F : S.FinImpProjectiveVarieties Z α γ w k N a)
    (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : impTheoremOmega) (h₁ : R.Exists2 s₁) (h₂ : R.Exists2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ fn270, R.Pred45 (s₂ • Z α + s₁ • Z γ) fn270) :
    let z₀ := S.K Z w
    let x2 := dist z₀ (S.aux11 a z₀)
    let m := totalOf R.n S.κ (fun j => w (α, j)) - totalOf R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.Struct41 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eq20 (oneNamespaceGlobalSystem (s₁ i, s₂ i)) ∧ ProjLine.IntegralIn (y i) (F.E i).eq_add) ∧
      k * nrm z₀ ^ 2 - m - k * x2 * nrm z₀ ≤ nrm x * nrm z₀ ∧ nrm x ≤ k * nrm z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ x2 + √(2 * m / k) := by
  intro z₀ x2 m
  have unit := hs.mono fun _ hi => hi.1
  have eq37 := ConeActMulAction.fn2.aux433 eqGt5
  obtain ⟨E, hE⟩ := UltrafilterFilterLeAtTopImp.isUniform6 eqGt5.1 eq37.2
  obtain ⟨x, y, rep, fibre⟩ := F.fn127.one_one4 h₁ h₂ hs
  have hx := F.fn127.truncMod hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.Def3 _ (updateEqGtOneZMod S E α γ w s₁ s₂) := S.def_eq_gt (eq37.eq_gt h6 h₂ unit hL).1 (hE.eq_gt h6 h₂ unit) w
  have norm : nrm (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = nrm z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_pow_eq]
    exact (S.eq27.inner__eq_sum_fin (eq37.eq_gt h6 h₂ unit hL) w w).trans (S.eq27.inner__eq_sum_fin eq37 w w).symm
  have subLe := dist_le_sum_dist_and_nrm_le S hN (fun v p => S.A.pushforwardEqRes p.2 ((F.E p.1).z v)) (fun v => updateEqGtAddZMod S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, imp2⟩ := aux339 hk hx hz (subLe.mono fun _ hp => hp.1) (F.tendsto_eq_gt_sum_dist_pushforwardEq_one eqGt5 h6 hE)
    (by simpa only [← sub_div] using (tendsto_eq_gt_totalOf S fun j => w (α, j)).sub (tendsto_eq_gt_totalOf S fun j => w (γ, j)))
    (nrm_nrm S w hE h6 hN h₂ unit) (mul_nrm_updateEq_pow S w hn hE h6 hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, imp2⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricSpaceZeroMulAction.abs_inner__abs_le_nrm_mul_nrm _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_eq_gt_nrm2 F.tendsto_primes_eq_gt_sum_nrm_pushforwardEq (subLe.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.nrmLeNrm a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end ImpImp5

end CoreLib.NSAbsFinEq
