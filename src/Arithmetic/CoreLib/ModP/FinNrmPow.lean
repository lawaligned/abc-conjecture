module

public import Arithmetic.CoreLib.ModP.InnerEqDiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.AbcSetup
open MetricCone Convexity ProjLine VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {G B L Z : VecImpCovec a} {w η : CurveReduction p M}

structure FinNrmPow (L G : VecImpCovec a) (η : CurveReduction p M) : Prop where
  fin : η.NeDefDefEq
  nrm_pow_eq : nrm η ^ 2 = eq63 G G / 2
  full : ∀ s, DefEqEq.eqEq3 (ptEmb p s) (G.fn203 s) η = eq63 G G / 2
  con : ∀ s, DefEqEq.eqEq3 (ptEmb p s) (L.fn203 s) η = eq63 L G / 2
  dg : η.fn179 = eq63 L G

namespace FinNrmPow

theorem fn116 (h : FinNrmPow L G η) {s t u} (hst : s ≠ t) (h6 : s ≠ u) (htu : t ≠ u) :
    Frame η (ptEmb p s) (ptEmb p t) (ptEmb p u) (L.fn203 s) (L.fn203 t) (G.fn203 u) where
  field15 := (ptEmb p).injective.ne hst
  ac := (ptEmb p).injective.ne h6
  field31 := (ptEmb p).injective.ne htu
  opposite2 := L.opposite13 hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [nrm_pow_eq_nrm_pow_div, h.nrm_pow_eq, h.full, two_mul]

theorem eq20 (h : FinNrmPow L G η) (s) : η.eq20 (ptEmb p s) = G.fn203 s :=
  eq410 (by rw [nrm_pow_eq_nrm_pow_div, h.nrm_pow_eq, h.full, two_mul])

theorem eqEq_eq10 (h : FinNrmPow L G η) (eqGt5 : ZeroAndZero Z L) (s) :
    DefEqEq.eqEq3 (ptEmb p s) (Z.fn203 s) η = eq63 L G / 2 - subInner_One Z L G := by
  obtain ⟨t, u, hst, h6, htu⟩ := ne_and_ne_and2 s
  rw [(h.fn116 hst h6 htu).eqEq_eq10 (struct58 eqGt5 hst), h.con, subInner_eq_sub_inner_ Z L G hst h6 htu]
  ring

theorem wdeg_eq (h : FinNrmPow L G η) (eqGt5 : ZeroAndZero Z L) :
    wdeg Z η = (p - 1) * eq63 L G / 2 - (p + 1) * subInner_One Z L G := by
  simp only [AbcSetup.wdeg_eq, h.eqEq_eq10 eqGt5, sum_eq_sum3, h.dg]
  ring
end FinNrmPow

theorem eq_and_eq_mul {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, h6, htu⟩ := ne_and_ne_and2 s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, h6]), Finset.sum_pair htu, Finset.sum_sub_distrib, sum_eq_sum3] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := ne_and_ne_and2 (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, sum_eq_sum3] at h h₃
  exact ⟨h₁, by linarith⟩

theorem finNrm_and_ge_zero (hL : L.NrmStarOne) : ∃ w : CurveReduction p M, FinNrmPow L L w ∧ ((p : ℝ≥0) - 1) • w = aux46 L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : CurveReduction p M := ((p : ℝ≥0) - 1)⁻¹ • aux46 L with hw
  have hS : L.S = (p - 1) * nrm (L.fn203 OnePoint.infty) := hL
  have hfin : w.NeDefDefEq := (leInner_map_ptEmb_aux L).fin.smul _
  have h15 : nrm w ^ 2 = eq63 L L / 2 := by
    rw [hw, nrm_smul_eq_mul_nrm, nrm_eq3, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', nrm_pow_eq_nrm_pow_div]
  have h8 : wdeg L w = (p - 1) * (eq63 L L / 2) := by
    have h₁ : wdeg L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * wdeg L (aux46 L) := DefEqEq.sum_smul_eq_mul _ _ _ _
    rw [h₁, wdeg_aux_eq_pow, hS, mul_pow, nrm_pow_eq_nrm_pow_div, NNReal.coe_inv, hm']
    field_simp
  rw [wdeg_eq] at h8
  obtain ⟨h₁, h₂⟩ := eq_and_eq_mul (x := fun s => DefEqEq.eqEq3 (ptEmb p s) (L.fn203 s) w) (n := eq63 L L / 2) (D := w.fn179)
    (fun s => by
      have := mul_eqEq_le_nrm (ptEmb p s) (L.fn203 s) w
      rw [nrm_pow_eq_nrm_pow_div, h15] at this
      linarith)
    (fun s t hst => eqEq_add_eqEq_le ((ptEmb p).injective.ne hst) (L.opposite13 hst) hfin) h8.ge
  exact ⟨w, ⟨hfin, h15, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : FinNrmPow L L w) (h : Eq4 G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem eq_add_and_eq : eq63 L G = eq63 G G + eq63 B G ∧ eq63 L B = eq63 B G + eq63 B B ∧ eq63 L L = eq63 L G + eq63 L B := by
  have hG := h.eq63 G.zeroAnd13 h.1.symm
  have hB := h.eq63 h.1 B.zeroAnd13
  have hL := h.eq63 (h.zeroAnd11 G.zeroAnd13 h.1.symm).symm (h.zeroAnd11 h.1 B.zeroAnd13).symm
  exact ⟨hG, by rw [hB, eq535 G], by rw [hL, eq535 G, eq535 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem eq553 {c e} (hce : c ≠ e) : G.fn203 c = L.fn203 c ⊞₂ B.fn203 e := by
  rw [h.fn203, Struct39.aux340 (B.opposite13 hce) (struct58 h.1 hce)]

include hw

theorem inner__eq_sub_div2 (e) : inner_ w (DefEqEq.fn274 _ (B.fn203 e)) = -eq63 L B / 2 := by
  have hB : ZeroAndZero L B := h.zeroAnd11 h.1 B.zeroAnd13
  obtain ⟨t, u, het, h9, htu⟩ := ne_and_ne_and2 e
  rw [(hw.fn116 het h9 htu).inner__eq_inner_13 (struct58 hB.symm het), inner__eq_sub_div hB h9.symm]

theorem nrm_pow_eq_div (e) : nrm (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) ^ 2 = eq63 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_add_and_eq h
  rw [nrm_pow_eq_nrm_pow_add_nrm, hw.nrm_pow_eq, ← inner__eq_nrm_pow2, DefEqEq.inner__eq_inner_13, inner__eq_div B.zeroAnd13, inner__eq_sub_div2 hw h]
  linarith

theorem frame_ptEmb {s e c} (h10 : s ≠ e) (h11 : s ≠ c) (h14 : e ≠ c) :
    Frame (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) (ptEmb p s) (ptEmb p e) (ptEmb p c) (L.fn203 s) (L.fn203 e) (G.fn203 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_add_and_eq h
  have hB : ZeroAndZero L B := h.zeroAnd11 h.1 B.zeroAnd13
  have hfin : DefEqEq.NeDefDefEq (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) := hw.fin.box (frobIter_neDef _)
  have h8 := eqEq_add_eqEq_add ((ptEmb p).injective.ne h10) ((ptEmb p).injective.ne h11) ((ptEmb p).injective.ne h14)
    (L.fn203 s) (L.fn203 e) (G.fn203 c) (B.fn203 e) hw.fin
  rw [hw.con, hw.con, hw.dg, inner__eq_sub_div hB h10, inner__eq_div hB, inner__eq_sub_div h.1 h14.symm, eq535 G B] at h8
  have hcon := DefEqEq.eqEq_add_le_eqEq w (ptEmb p c) (L.fn203 c) (B.fn203 e)
  rw [← eq553 h h14.symm, hw.con, inner__eq_inner_, inner__eq_sub_div2 hw h] at hcon
  have htwo := eqEq_add_eqEq_le ((ptEmb p).injective.ne h10) (L.opposite13 h10) hfin
  have hle := mul_eqEq_le_nrm (ptEmb p c) (G.fn203 c) (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e))
  rw [nrm_pow_eq_nrm_pow_div, nrm_pow_eq_div hw h] at hle
  refine ⟨(ptEmb p).injective.ne h10, (ptEmb p).injective.ne h11, (ptEmb p).injective.ne h14, L.opposite13 h10, hfin, ?_, ?_⟩
  · linarith
  · rw [nrm_pow_eq_nrm_pow_div, nrm_pow_eq_div hw h]
    linarith

theorem div_le_inner_ (e) : eq63 L G / 2 ≤ inner_ w (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) := by
  obtain ⟨-, -, h₃⟩ := eq_add_and_eq h
  have h₄ := inner__add_inner__inner_ w w (DefEqEq.fn274 _ (B.fn203 e))
  rw [inner__eq_nrm_pow2, hw.nrm_pow_eq, inner__eq_sub_div2 hw h] at h₄
  linarith

theorem eq552 (s e) : w ⊞₂ DefEqEq.fn274 _ (B.fn203 s) = w ⊞₂ DefEqEq.fn274 _ (B.fn203 e) := by
  by_cases h10 : s = e
  · rw [h10]
  obtain ⟨h₁, h₂, h₃⟩ := eq_add_and_eq h
  have hB : ZeroAndZero L B := h.zeroAnd11 h.1 B.zeroAnd13
  obtain ⟨c, h11, h14⟩ := ne_and_ne s e
  have h₄ := (frame_ptEmb hw h h10 h11 h14).inner__eq_inner_13 (struct58 hB.symm h10)
  rw [inner__eq_sub_div h.1 h11.symm, eq535 G B] at h₄
  have h₅ := inner__add_inner__inner_ (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) w (DefEqEq.fn274 _ (B.fn203 s))
  have h₆ := div_le_inner_ hw h e
  rw [inner__eq_inner_] at h₆
  refine (eq201 ?_).symm
  rw [nrm_pow_eq_div hw h, nrm_pow_eq_div hw h]
  linarith

theorem finNrm3 (e) : FinNrmPow L G (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) := by
  have hG : ZeroAndZero L G := h.zeroAnd11 G.zeroAnd13 h.1.symm
  have hfin : DefEqEq.NeDefDefEq (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) := hw.fin.box (frobIter_neDef _)
  have h15 : ∀ s, DefEqEq.eqEq3 (ptEmb p s) (G.fn203 s) (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) = eq63 G G / 2 := fun s => by
    obtain ⟨t, u, hst, h6, htu⟩ := ne_and_ne_and2 s
    have h₁ := (frame_ptEmb hw h htu hst.symm h6.symm).full
    have h₂ := mul_eqEq_le_nrm (ptEmb p s) (G.fn203 s) (w ⊞₂ DefEqEq.fn274 _ (B.fn203 u))
    rw [nrm_pow_eq_nrm_pow_div, nrm_pow_eq_div hw h, eq552 hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, DefEqEq.eqEq3 (ptEmb p s) (L.fn203 s) (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) = eq63 L G / 2 := fun s => by
    have h₁ := DefEqEq.eqEq_le_inner_ (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) (ptEmb p s) (L.fn203 s)
    rw [eq410 (z := G.fn203 s) (by rw [nrm_pow_eq_nrm_pow_div, nrm_pow_eq_div hw h, h15, two_mul]), inner__eq_div hG] at h₁
    have h₂ := DefEqEq.inner__sub_sqrt_dist w (w ⊞₂ DefEqEq.fn274 _ (B.fn203 e)) (ptEmb p s) 0 (L.fn203 s)
    have h₃ : dist (0 : M.F) (L.fn203 s) ^ 2 = eq63 L L / 2 := by rw [dist_comm]; exact nrm_pow_eq_nrm_pow_div L s
    rw [h₃, hw.nrm_pow_eq, hw.con, DefEqEq.eqEq_zero_eq_zero4, DefEqEq.eqEq_zero_eq_zero4] at h₂
    rw [show eq63 L L / 2 + eq63 L L / 2 - 2 * (eq63 L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [div_le_inner_ hw h e]
  refine ⟨hfin, nrm_pow_eq_div hw h e, h15, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, h9, htu⟩ := ne_and_ne_and2 e
    have h₁ := (frame_ptEmb hw h het.symm htu h9).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := ne_and_ne e e
    have h₁ := eqEq_add_eqEq_le ((ptEmb p).injective.ne het) (L.opposite13 het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end CoreLib.ModP.AbcSetup
