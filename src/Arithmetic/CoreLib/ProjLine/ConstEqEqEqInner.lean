module

public import Arithmetic.CoreLib.ProjLine.BoxProdFinMulEqGt
import Arithmetic.CoreLib.ProjLine.TendstoEqGtIntegralStepInnerFinSub

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section NSAuxTruncLe
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 s3 : SatIsSaturatedNamespace M) (c c' : Struct21 M)
theorem finEq_eq_finEq_theoremImp (z z' : M.F) (q : ℕ) : finEqGtAuxDef (z ⊞₂ z') q = finEqGtAuxDef z q ⊞₂ theoremImpStep fun _ => z' := by
  simp only [finEqGtAuxDef, theoremImp_eq_theoremImp_eq, RFiltration.aux_eq_aux6]
theorem dist_finEq_pow_eq (z z' : M.F) (q : ℕ) : dist (finEqGtAuxDef z q) (finEqGtAuxDef z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_finEq_eq_sqrt, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem finEq_geodPt_eq_geodPt (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    finEqGtAuxDef (geodPt z z' t) q = geodPt (finEqGtAuxDef z q) (finEqGtAuxDef z' q) t := by
  simp only [finEqGtAuxDef, geodPt_theoremImp_eq_theoremImp _ _ ht, geodPt_eq_geodPt (RFiltration.isometry_rFiltration_eq_gt _) z z' ht]
theorem Struct21.lawOn_eq_lawOn4 {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.eq20 p).lawOn = (c.eq20 p').lawOn :=
  RFiltration.lawOn_eq _ fun a => (RFiltration.real_ici_eq_step _ a).trans (((c.step a).dimOf_eq3 hp').trans ((c.step a).dimOf_eq3 hp).symm)
theorem Struct21.zero_le60 : 0 ≤ c.fn179 := integral_nonneg fun a => (c.step a).zero_le60
include hg
theorem SatIsSaturatedNamespace.tendsto_eq_gt14 (z : M.F) : Tendsto (fun q : ℕ => (inner_ (finEqGtAuxDef z q) (RFiltration.indic (𝔟.fn125 g q)) -
    inner_ (finEqGtAuxDef (0 : M.F) q) (RFiltration.indic (𝔟.fn125 g q))) / q) atTop (𝓝 (𝔟.eqEq3 g z)) := 𝔟.tendsto_eq_gt_innerFin hg z
theorem Struct21.tendsto_eq_gt14 (z : M.F) : Tendsto (fun q : ℕ => (inner_ (finEqGtAuxDef z q) (c.fn125 g hg q) -
    inner_ (finEqGtAuxDef (0 : M.F) q) (c.fn125 g hg q)) / q) atTop (𝓝 (c.eqEq3 g z)) := by
  simpa only [(c.innerFin_eq_sub hg z _).2, integral_div] using c.tendsto_eq_gt_integral_step_innerFin_sub hg z
theorem SatIsSaturatedNamespace.eqEq_eq_sub2 {z : M.F} {R : ℕ} (hz : IntegralIn z R) : 𝔟.eqEq3 g z = 𝔟.sub3 g z R :=
  𝔟.eqEq_eq_sub hg hz
theorem Struct21.eqEq_eq_sub2 {z : M.F} {R : ℕ} (hz : IntegralIn z R) : c.eqEq3 g z = c.sub3 g z R := by
  simp only [Struct21.eqEq3, Struct21.sub3, SatIsSaturatedNamespace.eqEq_eq_sub2 hg _ hz]
theorem SatIsSaturatedNamespace.eqEq_eq_integral_zero_one_eqEq_aux (z : M.F) :
    𝔟.eqEq3 g z = ∫ θ in (0 : ℝ)..1, 𝔟.eqEq3 g ((z.aux30 θ).aux26 1 0 one_pos) := 𝔟.eqEq_eq_integral_zero hg z
theorem SatIsSaturatedNamespace.eqEq_zero_eq_zero2 : 𝔟.eqEq3 g 0 = 0 := 𝔟.eqEq_zero_eq_zero hg
theorem SatIsSaturatedNamespace.eqEq_aux_eq_eqEq_add_mul2 (z : M.F) (a : ℝ) : 𝔟.eqEq3 g (z.aux30 a) = 𝔟.eqEq3 g z + a * 𝔟.fn262 :=
  𝔟.eqEq_eq_eqEq_add hg hg (𝔟.innerFin_aux_eq_innerFin hg z a)
theorem SatIsSaturatedNamespace.const_eqEq_eq_inner_ (S : M.Sub Unit) (z : M.F) : (SatIsSaturatedNamespace.const S).eqEq3 g z = inner_ (RFiltration.indic S) z := by
  have := (SatIsSaturatedNamespace.const S).eqEq_eq_eqEq_add hg hg (z := 0) (z' := z) (m := inner_ (RFiltration.indic S) z) fun q => by
    rw [SatIsSaturatedNamespace.const_innerFin_eq_inner_ hg, SatIsSaturatedNamespace.innerFin_zero_eq_zero, zero_add]
  rwa [SatIsSaturatedNamespace.eqEq_zero_eq_zero2 hg, zero_add] at this
theorem SatIsSaturatedNamespace.eqEq_le_eqEq5 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.eqEq3 g z ≤ 𝔟.eqEq3 g z' :=
  𝔟.eqEq_le_eqEq2 hg h
theorem SatIsSaturatedNamespace.eqEq_sub_eqEq_le_eqEq_sub_eqEq (h6 : s3 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.eqEq3 g z - s3.eqEq3 g z ≤ 𝔟.eqEq3 g z' - s3.eqEq3 g z' := by
  have := le_of_tendsto_of_tendsto' ((s3.tendsto_eq_gt_innerFin hg z').sub (s3.tendsto_eq_gt_innerFin hg z))
    ((𝔟.tendsto_eq_gt_innerFin hg z').sub (𝔟.tendsto_eq_gt_innerFin hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.innerFin_sub_innerFin_le s3 h6 h q) q.cast_nonneg
  linarith
theorem SatIsSaturatedNamespace.eqEq_eq_eqEq {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.eqEq3 g' z = 𝔟.eqEq3 g z := by
  simpa using 𝔟.eqEq_eq_eqEq_add hg hg' (m := 0) fun q => by rw [𝔟.innerFin_eq_innerFin hg hg' h, zero_mul, add_zero]
theorem SatIsSaturatedNamespace.eqEq_eq_inner__indic2 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.eqEq3 g z = inner_ (RFiltration.indic (𝔟.eq20 (subZeroOne g))) z := by
  have rk : FinSystem.dimOf (𝔟.eq20 (subZeroOne g)) = 𝔟.fn262 := 𝔟.dimOf_eq3 fun h => hg (by
    rw [subZeroOne, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have fn128 := 𝔟.eqEq_eq_inner__indic hg (z := z.aux30 (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.eqEq_aux_eq_eqEq_add_mul2 hg, RFiltration.inner__aux_eq_inner__add_mul_average, RFiltration.indic_average_eq, FinSystem.eq_dimOf, rk] at fn128
  exact add_right_cancel fn128
set_option linter.unusedSectionVars false in
theorem SatIsSaturatedNamespace.eqEq_eq_eqEq5 (γ : GL (Fin 2) K) (z : M.F) : (𝔟.fn217 γ).eqEq3 (g * γ) z = 𝔟.eqEq3 g z := by
  simp only [SatIsSaturatedNamespace.eqEq3, SatIsSaturatedNamespace.mul_eq15]
theorem SatIsSaturatedNamespace.eqEq_eq_eqEq7 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (z : M.F) :
    (𝔟.hom φ).eqEq3 g (FinSystem.fn101 φ hφ z) = 𝔟.eqEq3 g z := by
  simpa using 𝔟.eqEq_eq_eqEq_add hg hg (m := 0) fun q => by rw [𝔟.innerFin_eq_innerFin2 φ hφ, zero_mul, add_zero]
omit hg in
theorem SatIsSaturatedNamespace.pull_eqEq_ptMatrix_ge (Λ : Struct34 K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).eqEq3 (ptMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.eqEq3 (ptMatrix (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (ptMatrix v).det ≠ 0 := fun v => by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_eq_gt_innerFin (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendsto_eq_gt_innerFin (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.pull_innerFin_ptMatrix_ge, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end NSAuxTruncLe
end ProjLine
end CoreLib
