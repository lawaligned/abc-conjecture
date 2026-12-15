module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq
public import Arithmetic.CoreLib.ModP.Eqv2
import Arithmetic.CoreLib.ModP.NrmPowEqNrmPowSubNrm
import Arithmetic.CoreLib.ModP.SumMemErasePow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {a₂ : SysAction (GLfin p) N}
open VecImpCovec NSAnd3
namespace Imp2
variable {X G : VecImpCovec a} (Φ : Imp2 X 0)
theorem nrm_pow_eq2 : nrm Φ.H₀ ^ 2 = X.fn109 := by
  rw [fn109, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem Def4.predDef_predDef (h : Φ.Def4 G 0) {i : ℕ} (hi : i ≤ 2) : G.PredDefEqv i Φ.H₀ :=
  predDef6 (h i hi)
private theorem predDef_predDef {i : ℕ} (hi : i ≤ 2) : X.PredDefEqv i Φ.H₀ := predDef6 (Φ.aux25 i hi)
theorem Def4.pred_lmapDomain_succSucc_and_of_predDef_zero (h : Φ.Def4 G 0) :
    G.PredDefEqv 0 Φ.b ∧ ∀ v ψ, IsFinCovec p ψ → ψ v ≠ 0 → RFiltration.Pred64 (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (G.H (fn174 succSucc_injectiveTheorem ψ)) Φ.b ∧
      inner_ Φ.b (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) = 0 ∧ inner_ Φ.b (G.H (fn174 succSucc_injectiveTheorem ψ)) = 0 :=
  ⟨predDef_zero6 Φ (h.predDef_predDef Φ (by norm_num)), fun _ _ hψ fn94 =>
    ⟨pred_lmapDomain_succSucc Φ (h.predDef_predDef Φ le_rfl) hψ fn94, inner__lmapDomain_succSucc_eq Φ (h.predDef_predDef Φ le_rfl) hψ fn94⟩⟩
theorem pred_lmapDomain_succSucc_and_inner__succSucc_eq (h : sub5 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : IsFinCovec p ψ) (h0 : ψ (e p 0) = 0)
    (fn94 : ψ v ≠ 0) : RFiltration.Pred64 (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (G.H (fn174 succSucc_injectiveTheorem ψ)) Φ.H₀ ∧ inner_ Φ.H₀ (G.H (fn174 succSucc_injectiveTheorem ψ)) = 0 :=
  pred_lmapDomain_succSucc_and2 Φ (predDef6 h) (ne_zero12 0) hψ h0 fn94
theorem predDef_add_one_and {ε : ℝ} (Φ : Imp2 X ε) (hc : ZeroAndZero X G) (h : sub5 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.PredDefEqv (i + 1) Φ.b ∧ G.PredDefEqv (i + 1) Φ.zero5 := by
  have hb := predDef_add_one Φ (predDef6 h) i
  have ho := opposite9 G (i + 1)
  exact ⟨hb, ho.pred83 hb (ho.pred_smul6 (hc.predDef3 G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem pred88 {z : M.F} (h₀ : X.PredDefEqv 0 z) (h₁ : X.PredDefEqv 1 z) :
    RFiltration.Pred64 X.V X.V' z ∧ inner_ z X.V = inner_ z (X.f 0) + inner_ z (X.f 1) := by
  have hf := predDef7 X (i := 1) (j := 0) one_ne_zero
  have hh := X.zeroAnd13.predDef3 X (i := 1) (j := 0) zero_ne_one
  exact ⟨(opposite9 X 1).pred70 (opposite9 X 0) hf hh h₁ h₀, (opposite9 X 1).inner__add_inner__inner_ hf h₁⟩
private theorem inner__zero_add_inner_ : inner_ Φ.H₀ (X.f 0) + inner_ Φ.H₀ (X.f 1) = (p + 1) * nrm (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.absInner_Zero)
theorem pred94 : RFiltration.Pred64 X.V X.V' Φ.H₀ ∧ inner_ Φ.H₀ X.V = (p + 1) * nrm (X.f 0) ^ 2 :=
  (pred88 (Φ.predDef_predDef zero_le_two) (Φ.predDef_predDef one_le_two)).imp_right fun h => h.trans Φ.inner__zero_add_inner_
theorem inner__one_eq_inner_ : inner_ Φ.H₀ (X.f 1) = (p + 1) * nrm (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.inner__zero_add_inner_]
theorem inner__zero_eq_add : inner_ Φ.b (X.f 0) = (p + 1) * nrm (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [inner__zero_eq_inner_ Φ (Φ.predDef_predDef zero_le_two), g]
  ring
private theorem predDef_zero4 : X.PredDefEqv 0 Φ.b := predDef_zero6 Φ (Φ.predDef_predDef zero_le_two)
private theorem inner__zero_eq_sub : inner_ Φ.b (X.h 0) = -((p + 1) * nrm (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(opposite9 X 0).inner__eq_sub_inner_ Φ.predDef_zero4, inner__zero_eq_add]
theorem zero_ge_zero_add : Φ.zero5 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((opposite9 X 0).symm.smul _).eq528 ((opposite9 X 0).symm.pred_smul7 Φ.predDef_zero4.symm _)
theorem nrm_pow_eq_add : nrm Φ.b ^ 2 = (p + 1) ^ 2 * nrm (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + nrm Φ.zero5 ^ 2 := by
  rw [zero5, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__zero_eq_sub, (opposite9 X 0).nrm_eq_nrm]
  push_cast
  ring
theorem inner__sig_zero_eq : inner_ Φ.sig Φ.zero5 = nrm Φ.zero5 ^ 2 := by
  have l := opposite9 X 0
  have V := X.opposite7
  have hh := X.zeroAnd13.predDef3 X (i := 1) (j := 0) zero_ne_one
  obtain ⟨h6, x2⟩ := pred88 Φ.predDef_zero4 (predDef_add_one Φ (Φ.predDef_predDef le_rfl) 0)
  obtain ⟨h8, x3⟩ := pred88 l.pred81 hh
  have p3 : X.PredDefEqv 0 X.V' := l.pred83 l.pred81 (X.zeroAnd13.predDef3 X one_ne_zero)
  have p4 : X.PredDefEqv 0 Φ.sig := l.pred83 (Φ.predDef_predDef zero_le_two) (l.pred_smul6 p3 _)
  have h₁ : inner_ (X.h 0) (X.f 1) = 0 := by
    rw [inner__eq_inner_, X.zeroAnd13.inner__eq_sub (isFinCovec_coordFn 0) (ne_zero12 1)]
    simp
  have h₂ : inner_ (X.h 0) (X.f 0) = -nrm (X.f 0) ^ 2 := (inner__eq_inner_ _ _).trans (nrm_eq_nrm_and l).2.1
  have h₃ : inner_ (X.h 0) Φ.H₀ = inner_ Φ.b (X.h 0) := by
    rw [inner__eq_inner_, l.inner__eq_sub_inner_ (Φ.predDef_predDef zero_le_two), l.inner__eq_sub_inner_ Φ.predDef_zero4, inner__zero_eq_inner_ Φ (Φ.predDef_predDef zero_le_two)]
  have h9 : inner_ Φ.b Φ.sig = nrm Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * inner_ Φ.b (X.h 0) := by
    rw [sig, V.symm.inner__smul_eq_inner__add_mul_inner_ Φ.pred94.1.symm h6.symm, V.inner__eq_sub_inner_ h6, x2, (inner__add_one_eq Φ (Φ.predDef_predDef le_rfl) 0).1,
      inner__eq_inner_, inner__eq_nrm_pow3 Φ (ne_zero12 0), l.inner__eq_sub_inner_ Φ.predDef_zero4]
    push_cast
    ring
  have h10 : inner_ (X.h 0) Φ.sig = inner_ Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * nrm (X.f 0) ^ 2 := by
    rw [sig, V.symm.inner__smul_eq_inner__add_mul_inner_ Φ.pred94.1.symm h8.symm, V.inner__eq_sub_inner_ h8, x3, h₁, h₂, h₃]
    push_cast
    ring
  have x4 := Φ.nrm_pow_eq_add
  rw [zero5, l.symm.inner__smul_eq_inner__add_mul_inner_ Φ.predDef_zero4.symm p4.symm, inner__eq_inner_, h9, inner__eq_inner_ Φ.sig, h10, inner__zero_eq_sub, ← zero5]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.totalOf = 1)
include hM
theorem nrm_sig_pow_eq : nrm Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : nrm X.V' ^ 2 = 2 * nrm (X.f 0) ^ 2 := by
    rw [X.opposite7.nrm_eq_nrm, VecImpCovec.V, nrm_pow_eq_nrm_pow_add_nrm, X.inner_ZeroOneEqZero, X.nrm_eq2 (ne_zero12 1)]
    ring
  rw [sig, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq2, eq_add_one_pow hM, nrm_smul_eq_mul_nrm, mul_pow, hV, inner__smul_eq_mul_inner_2, X.opposite7.inner__eq_sub_inner_ Φ.pred94.1,
    Φ.pred94.2]
  push_cast
  ring
section ImpEq
variable {a' : SysAction (GLfin p) N} {c : FintypeSubApp (a.comp (theoremGLfinOne p succSucc_injectiveTheorem)) a'} {b' : N.F}
  (hc : FinSystem.OppositeInner_Eq c.toFintypeSubImp Φ.b b')
include hc
private theorem pow_add_one_mul_nrm_zero_pow : (p ^ 2 + 1) * nrm (fn3 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * nrm Φ.zero5 ^ 2) ≤
    fn233 (fun s => fn3 Φ c b' (absInftyEqGtOne s)) ^ 2 := by
  have h₁ := Φ.aux38.trans_eq (add_zero _)
  have h₂ := eq_gt_absInfty_zero Φ hc hM (Φ.predDef_predDef zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (nrm Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * nrm (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * inner_ Φ.b (X.f 0)) =
      (p + 1) ^ 2 * nrm Φ.b ^ 2 + p ^ 2 * nrm (X.f 0) ^ 2 - 2 * p * (p + 1) * inner_ Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, inner__zero_eq_add, nrm_pow_eq_add] at h₂
  rw [eq_add_one_pow hM] at h₁
  rw [nrm_pow_eq_nrm_pow_sub_nrm Φ hc (ne_zero12 0), nrm_pow_eq2, eq_add_one_pow hM, nrm_pow_eq_add]
  linarith
private theorem pow_div_le_nrm_zero_pow_add (hb' : ∀ g, a'.unit2 g b' = b') :
    X.S ^ 2 / 2 ≤ nrm Φ.zero5 ^ 2 + inner_ (fn3 Φ c b' (e p 0)) (fn3 Φ c b' (e p 1)) := by
  have h₁ := Φ.pow_add_one_mul_nrm_zero_pow hM hc
  have h₂ := pow_le_pow_add_one_mul_add ((totalOf_eq_totalOf2 c.toFintypeSubImp).trans hM) (fun s => fn3 Φ c b' (absInftyEqGtOne s))
    (fun s => nrm_pow_eq_nrm_pow_sub_nrm Φ hc (absInfty_ne_zero2 s)) fun _ _ h => inner__absInfty_eq_inner_ Φ hb' h
  rw [nrm_pow_eq_nrm_pow_sub_nrm Φ hc (ne_zero12 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end ImpEq
theorem pow_div_le_nrm : X.S ^ 2 / 2 ≤ nrm Φ.zero5 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := oppositeInner_tow976979_and_unit_eq ⟨M, a.comp (theoremGLfinOne p succSucc_injectiveTheorem), hM⟩ Φ.b Φ.unit_theoremG_succSucc_eq2
  linarith [Φ.pow_div_le_nrm_zero_pow_add hM hc hb', inner__zero_one_le Φ hc hb']
theorem zero13 (hb : nrm Φ.zero5 ^ 2 ≤ X.S ^ 2 / 2) {a' : SysAction (GLfin p) N} (c : FintypeSubApp (a.comp (theoremGLfinOne p succSucc_injectiveTheorem)) a')
    {b' : N.F} (hc : FinSystem.OppositeInner_Eq c.toFintypeSubImp Φ.b b') (hb' : ∀ g, a'.unit2 g b' = b') :
    ∃ Q : Zero2 a', (∀ v, Q.F v = c.unit2 (Φ.H v) ⊞₂ b') ∧ Q.Pred62 ∧
      (p ^ 2 + 1) * nrm (Q.F (e p 0)) ^ 2 ≤ fn233 (fun s => Q.F (absInftyEqGtOne s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.unit2 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : VecImpCovec a, Φ.Def4 G 0 → ∃ G' : VecImpCovec a', c.Pred10 (G.eq52 succSucc_injectiveTheorem) G' ∧ Q.Def4 G' := by
  have hbl : nrm Φ.zero5 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.pow_div_le_nrm hM)
  have neImpImp : inner_ (fn3 Φ c b' (e p 0)) (fn3 Φ c b' (e p 1)) = 0 :=
    le_antisymm (inner__zero_one_le Φ hc hb') (by linarith [Φ.pow_div_le_nrm_zero_pow_add hM hc hb'])
  have star : (p ^ 2 + 1) * nrm (fn3 Φ c b' (e p 0)) ^ 2 ≤ fn233 (fun s => fn3 Φ c b' (absInftyEqGtOne s)) ^ 2 := by
    have := Φ.pow_add_one_mul_nrm_zero_pow hM hc
    rw [hbl] at this
    linarith
  have flat : fn3 Φ c b' (e p 0 + e p 1) ⊞₂ fn3 Φ c b' (e p 1) = fn3 Φ c b' (e p 0) ⊞₂ fn3 Φ c b' (e p 1) := by
    have := eq126 (fun s => fn3 Φ c b' (absInftyEqGtOne s))
      (fun s => (nrm_pow_eq_nrm_pow_sub_nrm Φ hc (absInfty_ne_zero2 s)).trans (nrm_pow_eq_nrm_pow_sub_nrm Φ hc (ne_zero12 0)).symm)
      (fun _ _ h => (inner__absInfty_eq_inner_ Φ hb' h).trans neImpImp) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [absInftyEqGtOne, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [eq70, this, eq70]
  refine ⟨⟨fn3 Φ c b', fun g _ => unit_eq_one Φ hb' g, fun r v hr => by rw [fn3, Φ.zModNeZeroImpSmul2 r v hr, fn3], zero_average_eq_zero2 Φ hc, neImpImp,
    flat⟩, fun _ => rfl, fun _ => inner__zero_le_zero Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have field35 : X.PredDefEqv 2 Φ.H₀ := Φ.predDef_predDef le_rfl
    have h₁ := (pred_unit_and_inner__unit_eq_inner_ Φ hc (opposite9 X 1) (predDef_add_one Φ field35 0) (Φ.predDef_predDef one_le_two)).2
    rw [(inner__add_one_eq Φ field35 0).1, inner__one_eq_inner_] at h₁
    change dist (fn3 Φ c b' (e p 0)) _ ^ 2 = _
    rw [FintypeSubApp.unit2, dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, h₁, nrm_pow_eq_nrm_pow_sub_nrm Φ hc (ne_zero12 0), nrm_pow_eq2, eq_add_one_pow hM,
      nrm_pow_eq_add, hbl, nrm_unit_eq_nrm3, X.nrm_eq2 (ne_zero12 1)]
    push_cast
    ring
  ·
    have field35 : G.PredDefEqv 2 Φ.H₀ := hG.predDef_predDef Φ le_rfl
    have x2 := predDef_add_one Φ field35 0
    have addMulAddAddMulPowAdd : G.PredDefEqv 1 (Φ.H (e p 1)) := by
      simpa using (pred_lmapDomain_succSucc_and2 Φ field35 (v := e p 0) (ne_zero12 1) (isFinCovec_coordFn 0) (by simp) (by simp)).1
    have hk : c.Pred64 (G.eq52 succSucc_injectiveTheorem) := by
      rw [FintypeSubApp.Pred64, eq436, eq459]
      exact (opposite_unit_and_pred_unit_and_pred hc (opposite9 G 1) x2).1
    have Pred33 := pred_map2 c hk
    refine ⟨_, Pred33, ?_⟩
    rw [Zero2.Def4, PredDefEqv, PredDefEqv, Pred33.1, Pred33.2, eq436, eq459]
    exact ⟨(pred_unit_and_inner__unit_eq_inner_ Φ hc (opposite9 G 1) x2 (hG.predDef_predDef Φ one_le_two)).1, (pred_unit_and_inner__unit_eq_inner_ Φ hc (opposite9 G 1) x2 addMulAddAddMulPowAdd).1⟩
end Imp2
theorem compatEq2 [IsAlgClosed K] (hM : M.totalOf = 1) {X P : VecImpCovec a} (hc : ZeroAndZero X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * nrm (P.f 0) ^ 2 ≤ P.fn109)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : CompatEqSection X P := by
  have hu := nrmStar3 hM hs
  refine ⟨hc, hu, le_antisymm (le_field2 hM X hu) ((sq_le_sq₀ dist_nonneg (zero_le_nrm _)).1 ?_)⟩
  rw [dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__eq_inner_] at hd
  push_cast at hd
  change field32 X P ^ 2 ≤ X.S ^ 2
  rw [field_pow_eq_add hc]
  linarith

end CoreLib.ModP
