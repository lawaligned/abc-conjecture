module

public import Arithmetic.CoreLib.ModP.PredAndVarTAnd
public import Arithmetic.CoreLib.ModP.EqLimEqGt
public import Arithmetic.CoreLib.ModP.InnerZeroUnitTheoremAt
public import Arithmetic.CoreLib.ModP.Lemmas4
public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
import Arithmetic.CoreLib.ModP.InnerUnitEqInner
import Arithmetic.CoreLib.ModP.NrmUnitEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open VecImpCovec
private theorem pow_add_pow_le2 {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {σ u w : X}
    (hu : nrm u ^ 2 ≤ inner_ σ u) (hw : nrm w ^ 2 ≤ inner_ σ w) (h : inner_ u w ≤ 0) : nrm u ^ 2 + nrm w ^ 2 ≤ nrm σ ^ 2 := by
  have h₁ := inner__add_inner__inner_ σ u w
  have h₂ := (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm σ (u ⊞₂ w))
  have h₃ := nrm_pow_eq_nrm_pow_add_nrm u w
  nlinarith [sq_nonneg (nrm σ - nrm (u ⊞₂ w))]
open NSDistUnitAux in
theorem def_zero_and_nrm {s3 O₁ : Struct25 K (GLfin p)} (j : HomTov747052DimOf s3.a O₁.a) (hc : Struct3 s3.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → VecImpCovec s3.a) (h : ∀ i k, ZeroAndZero (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : Struct25 K (GLfin p)) (i : HomTov747052DimOf O₁.a O₂.a) (Φ : Imp2 (((𝒢 i₀).fn266 j).fn266 i) 0),
      (∀ k, Φ.Def4 (((𝒢 k).fn266 j).fn266 i) 0) ∧
      nrm Φ.zero5 ^ 2 ≤ (((𝒢 i₀).fn266 j).fn266 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ predPred aux25 cut using fun n => pred_and_def_and s3.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => Imp2.inner__zero_unit_theoremAt s3.one hc (Φ n) (predPred n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := nonempty_extCls (hyperfilter ℕ) O₁.eq9
  have one : ∀ _ : ℕ, O₁.M.totalOf = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨h6, hbl⟩, ⟨h8, h9⟩, hK, -⟩ := Imp2.aux363 E hε fun n => (Φ n).map s3.one j
  obtain ⟨x2, ⟨x3, hbq⟩, ⟨x4, h10⟩, -⟩ :=
    Imp2.aux363 (E.eq52 (fn119 p)) hε fun n => (Ψ n).map s3.one (j.eq52 (fn119 p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).map_def s3.one j (aux25 n k), ?_⟩
  simp only [Imp2.map_zero_eq_unit, Imp2.sig_eq_sig, HomTov747052DimOf.unit_eq_unit9] at h6 hbl h8 h9 x3 hbq x4 h10
  replace hbq : x2.zero5 = E.U.lim fun n => j.unit2 (Ψ n).zero5 := hbq
  replace h10 : x2.sig = E.U.lim fun n => j.unit2 (Ψ n).sig := h10
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.unit2 (theoremAtSwapTheorem p 0 1) x2.zero5 := ⟨_, rfl⟩
  have h11 : w = E.U.lim fun n => j.unit2 (s3.a.unit2 (theoremAtSwapTheorem p 0 1) (Ψ n).zero5) := by
    simp only [hw, hbq, E.unit_eq_gt_unit3 _ x3, j.unit_eq_unit16]
  have pdeg : Pred31 (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.unit2 (s3.a.unit2 (theoremAtSwapTheorem p 0 1) (Ψ n).zero5) :=
    x3.aux461 fun n => by rw [j.unit_eq_unit16]; exact FinSystem.lawOn_eq_lawOn7 _ _ _
  have h14 : nrm w = nrm x2.zero5 := hw ▸ NSAnd3.nrm_unit_eq_nrm _ _ _
  have neImpImp : inner_ Φ'.zero5 w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_eq_gt_nrm2 one x3)
    rw [zero_mul] at lim
    rw [hbl, h11]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_eq_gt_inner__inner_ one h6 pdeg) lim fun n => ?_
    simpa only [inner__unit_eq_inner_4, nrm_unit_eq_nrm2] using indep n
  have col : nrm w ^ 2 ≤ inner_ Φ'.sig w := by
    have lim := (E.U.tendsto_eq_gt_inner__inner_ one x4 x3).sub hε
    have lim' := E.U.tendsto_eq_gt_inner__inner_ one h8 pdeg
    rw [sub_zero, ← h10, ← hbq, x2.inner__sig_zero_eq, ← h14] at lim
    rw [← h9, ← h11] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [inner__unit_eq_inner_4] using cut n
  have sum := pow_add_pow_le2 Φ'.inner__sig_zero_eq.ge col neImpImp
  have low := x2.pow_div_le_nrm T.src.one
  rw [eq452 O₁.one, eq452 s3.one, eq417 s3.one] at low
  rw [Φ'.nrm_sig_pow_eq T.src.one, h14] at sum
  rw [eq452 O₁.one, eq452 s3.one] at sum ⊢
  linarith
theorem fn11 (O : Struct25 K (GLfin p)) {ι : Type} [Fintype ι] (𝒢 : ι → VecImpCovec O.a) (h : ∀ i k, ZeroAndZero (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : Struct25 K (GLfin p)) (d : FintypeSubApp O.a O'.a) (𝒢' : ι → VecImpCovec O'.a) (P : VecImpCovec O'.a),
      (∀ i, d.Pred10 (𝒢 i) (𝒢' i)) ∧ (∀ i, ZeroAndZero (𝒢' i) P) ∧ CompatEqSection (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := aux74 succSucc_injectiveTheorem O.eq9
  obtain ⟨O₁, s3, d₁, j, x2, hc, h₁⟩ := struct_and_pred T.src (fun i => (𝒢 i).fn266 σ.E.i)
    fun i k => (zeroAnd_iff_zeroAnd2 _).2 (h i k)
  have h₀ : ∀ i k, ZeroAndZero (x2 i) (x2 k) := fun i k =>
    (zeroAnd_iff_zeroAnd2 j).1 ((h₁ i).zeroAnd11 (h₁ k) ((zeroAnd_iff_zeroAnd2 _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := def_zero_and_nrm j hc x2 h₀ i₀
  obtain ⟨x3, c, b', hgr, hb'⟩ := oppositeInner_tow976979_and_unit_eq (O₂.eq52 (theoremGLfinOne p succSucc_injectiveTheorem)) Φ.b Φ.unit_theoremG_succSucc_eq2
  obtain ⟨Q, -, x4, h6, hdist, hG⟩ := Φ.zero13 O₂.one hb c hgr hb'
  obtain ⟨x5, x6, P, hP, hG'⟩ := Q.pred_and_zeroAnd_of_exists_struct x3 x4
  choose G₃ x7 hQ using fun k => hG _ (hK k)
  choose x8 x9 hcomp using fun k => hG' _ (hQ k)
  have Pred33 : ∀ k, (σ.E'.i.eq54.trans ((d₁.eq52 _).trans ((i₂.eq54.eq52 _).trans (c.trans x6)))).Pred10
      (𝒢 k) (x8 k) := fun k =>
    ((pred79 σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.eqv2 (𝒢 k))).trans
      (((h₁ k).eq52 succSucc_injectiveTheorem).trans (((pred79 i₂ _).eq52 succSucc_injectiveTheorem).trans ((x7 k).trans (x9 k))))
  refine ⟨x5, _, x8, P, Pred33, hcomp, compatEq2 x5.one (hcomp i₀)
    (x := (((x2 i₀).fn266 j).fn266 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := le248 (O₂.eq52 (theoremGLfinOne p succSucc_injectiveTheorem)).one ((x7 i₀).trans (x9 i₀))
    rw [eq422 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := le_eq_gt_unit x3.one x6.toFintypeSubImp fun s => Q.F (absInftyEqGtOne s)
    have h₃ : P.fn109 = fn233 (fun s => x6.toFintypeSubImp.unit2 (Q.F (absInftyEqGtOne s))) ^ 2 := by
      simp only [fn109, fieldEqGt, fn233, fun s => hP _ (absInfty_ne_zero2 s)]; rfl
    have h₄ : nrm (P.f 0) = nrm (Q.F (e p 0)) := by
      rw [f, hP _ (ne_zero12 0)]; exact nrm_unit_eq_nrm3 _ _
    rw [h₃, h₄]
    exact h6.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (ne_zero12 0), (x9 i₀).1, (x7 i₀).1, eq436]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (lipschitzWith_one_unit2 x6.toFintypeSubImp).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.unit2 ((((x2 i₀).fn266 j).fn266 i₂).f 1))
    rw [unit_smul_eq_smul3] at h₂
    simpa [FintypeSubApp.unit2] using h₂

end CoreLib.ModP
