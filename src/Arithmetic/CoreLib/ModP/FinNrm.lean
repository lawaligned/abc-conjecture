module

public import Arithmetic.CoreLib.ModP.FinNrmPow
public import Arithmetic.CoreLib.ModP.SubInnerSmulEqMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.AbcSetup
open MetricCone Convexity ProjLine VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X G L P R T T' W : VecImpCovec a} {η : CurveReduction p M}

structure FinNrmEq (L G : VecImpCovec a) (η : CurveReduction p M) : Prop where
  fin : η.NeDefDefEq
  nrm_pow_eq : nrm η ^ 2 = eq63 G G / 2
  fib : ∀ s, η.eq20 (ptEmb p s) = G.fn203 s
  deg : ∀ Z, ZeroAndZero Z L → wdeg Z η = (p - 1) * eq63 L G / 2 - (p + 1) * subInner_One Z L G

theorem FinNrmPow.finNrm2 (h : FinNrmPow L G η) : FinNrmEq L G η := ⟨h.fin, h.nrm_pow_eq, h.eq20, fun _ => h.wdeg_eq⟩

theorem FinNrmEq.smul (h : FinNrmEq L G η) (t : ℝ≥0) : FinNrmEq L (t • G) (t • η) where
  fin := h.fin.smul t
  nrm_pow_eq := by rw [nrm_smul_eq_mul_nrm, mul_pow, h.nrm_pow_eq, smul_eq_mul11]; ring
  fib s := by rw [DefEqEq.smul_eq_smul38, h.fib, smul_eq_smul29]
  deg Z eqGt5 := by
    have h₁ : AbcSetup.wdeg Z (t • η) = t * AbcSetup.wdeg Z η := DefEqEq.sum_smul_eq_mul _ _ _ _
    rw [h₁, h.deg Z eqGt5, smul_eq_mul8, subInner_smul_eq_mul_subInner]
    ring

theorem finNrm (hL : L.NrmStarOne) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : CurveReduction p M, FinNrmEq L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (smul12 L le_self_add) (zeroAnd_smul2 (zeroAnd4 hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [inv_smul_eq2 hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := finNrm_and_ge_zero hL
  exact ⟨_, by simpa only [smul_inv_smul_eq2 hc] using (finNrm3 hw hB OnePoint.infty).finNrm2.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.totalOf = 1)
include hM

theorem sub_one_mul_div (hR : R.NrmStarOne) (hP : P.NrmStarOne) (hPR : ZeroAndZero P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * eq63 R G / 2 ≤ subInner_One ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := finNrm hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := le274 ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [nrm_eq_zero_iff.1 ((nrm_eq3 _).trans (hP.div_ge_zero_add hM)), inner__zero_eq_zero3, hη.deg _ (zeroAnd_smul hPR _)] at h₁
  have h₂ := subInner_smul_eq_mul ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [VecImpCovec.smul_eq_mul_smul, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem pow_le_pow_sub_mul_add_one (hR : R.NrmStarOne) (h : ZeroAndZero X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * subInner_One X R R +
    2 * ((p + 1) * dist (X.fn203 OnePoint.infty) (R.fn203 OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := finNrm_and_ge_zero hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h6 : ∀ Z : VecImpCovec a, wdeg Z (aux46 R) = (p - 1) * wdeg Z w := fun Z => by
    have h₁ : wdeg Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * wdeg Z w := DefEqEq.sum_smul_eq_mul _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := pow_sub_pow_sub2 h
  rw [h6, h6, hw.wdeg_eq h, hw.wdeg_eq R.zeroAnd13, subInner_eq_sub_div (Le.aux37 R) R.zeroAnd13 R.zeroAnd13] at h₁
  linarith

section Sec124
variable (hc : ZeroAndZero T T') (hW : Eq4 (((p : ℝ≥0) + 1) • G) T' W) (hW' : Eq4 ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem zeroAnd_and_zeroAnd : ZeroAndZero G T ∧ ZeroAndZero G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨zeroAnd8 hk (hW.symm.zeroAnd14 hc.symm (zeroAnd2 hW')), zeroAnd8 hk hW.1⟩

omit hc in
theorem add_one_mul_add_eq_mul_add {Z : VecImpCovec a} (hG : ZeroAndZero G Z) (hL : ZeroAndZero L Z) (hT : ZeroAndZero T Z) (hT' : ZeroAndZero T' Z) :
    (p + 1) * eq63 G Z + eq63 T' Z = 2 * eq63 L Z + eq63 T Z := by
  have h₁ := hW.eq63 (zeroAnd_smul hG _) hT'
  have h₂ := hW'.eq63 (zeroAnd_smul hL _) hT
  rw [smul_eq_mul10] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end Sec124

theorem star_one_ptEmb_eq (hL : L.NrmStarOne) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : ZeroAndZero T T') (h0 : eq63 T T' = 0) (hW : Eq4 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : Eq4 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (ptEmb p s) = T.fn203 s ⊞₂ T'.fn203 s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨h8, h9⟩ := zeroAnd_and_zeroAnd hc hW hW'
  have h10 := h₁.zeroAnd11
  have h11 := (zeroAnd4 hT).symm
  have h14 := (zeroAnd4 hT').symm
  have h15 := add_one_mul_add_eq_mul_add hW hW' G.zeroAnd13 h10.symm h8.symm h9.symm
  have eL := add_one_mul_add_eq_mul_add hW hW' h10 L.zeroAnd13 h11.symm h14.symm
  have eT := add_one_mul_add_eq_mul_add hW hW' h8 h11 T.zeroAnd13 hc.symm
  have h16 := add_one_mul_add_eq_mul_add hW hW' h9 h14 hc T'.zeroAnd13
  rw [eq535 T' T, h0] at eT
  rw [h0] at h16
  obtain ⟨ξ, hξ⟩ := finNrm hL hT
  have h17 : wdeg G ξ = eq63 T T / 2 := by
    rw [hξ.deg G h10, subInner_eq_subInner, subInner_eq_sub_div h₁ h8 h11]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).NrmStarOne := by simpa only [zpow_neg_one] using hL.ge_zero_pow_smul hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [inv_smul_eq2 hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨field47, h18⟩ := finNrm (G := T') (c := c * p) hL' (by rwa [← VecImpCovec.smul_eq_mul_smul, smul_inv_smul_eq2 hp])
  have h19 : wdeg G field47 = eq63 T' T' / 2 := by
    rw [h18.deg G h₂'.zeroAnd11.symm, subInner_eq_sub_div h₂' (zeroAnd_smul h14 _) h9, smul_eq_mul10]
    have : eq63 T' T' = 2 * eq63 L T' - (p + 1) * eq63 G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have h6 : wdeg G ξ + wdeg G field47 ≤ wdeg G (ξ ⊞₂ field47) := DefEqEq.sum_add_sum_le_sum _ _ hξ.fin h18.fin
  have hip : inner_ ξ field47 ≤ 0 := by
    simpa only [hξ.fib, h18.fib, inner__eq_div hc, h0, zero_div] using DefEqEq.inner__le_inner_6 ξ field47 (ptEmb p s)
  have h20 := nrm_pow_eq_nrm_pow_add_nrm ξ field47
  rw [hξ.nrm_pow_eq, h18.nrm_pow_eq] at h20
  have hS : G.S ^ 2 ≤ eq63 T T / 2 + eq63 T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ field32 G L ^ 2 := pow_le_pow_left₀ (zero_le_nrm _) (le_field2 hM G hL) 2
    rw [field_pow_eq_add h10, ← eq519, ← eq519] at h₃
    rw [eq535 T' G, eq535 L G, eq535 T G] at h15
    rw [eq535 T' L, eq535 T L] at eL
    nlinarith
  have hh : ξ ⊞₂ field47 = aux46 G := (leInner_map_ptEmb_aux G).eq135 (hξ.fin.box h18.fin) (by
    change _ ≤ 2 * wdeg G (ξ ⊞₂ field47) - _
    rw [nrm_eq3]
    linarith)
  have h22 : 0 ≤ inner_ ξ field47 := by
    rw [hh, wdeg_aux_eq_pow] at h6
    rw [hh, nrm_eq3] at h20
    linarith
  rw [← aux_eq_star_one, ← hh, DefEqEq.eq499, hξ.fib, h18.fib]
  rwa [hξ.fib, h18.fib, inner__eq_div hc, h0, zero_div]

end CoreLib.ModP.AbcSetup
