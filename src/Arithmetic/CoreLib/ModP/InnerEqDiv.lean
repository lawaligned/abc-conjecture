module

public import Arithmetic.CoreLib.ModP.SubInnerOne
public import Arithmetic.CoreLib.ModP.MulEqEqLeNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.AbcSetup
open MetricCone Convexity ProjLine VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

theorem card_onePoint_zMod_eq_add_one : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have h : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card p]
  exact h

theorem le59 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem ne_and_ne (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have h : ({s, t} : Finset (OnePoint (ZMod p))).card < (Finset.univ : Finset (OnePoint (ZMod p))).card := by
    have := (Fact.out : p.Prime).two_le
    have := Finset.card_le_two (a := s) (b := t)
    rw [Finset.card_univ, card_onePoint_zMod_eq_add_one]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩

theorem ne_and_ne_and2 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, ht, -⟩ := ne_and_ne s s
  obtain ⟨u, hu, hu'⟩ := ne_and_ne s t
  exact ⟨t, u, ht, hu, hu'⟩

theorem sum_eq_sum3 (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  rw [Finset.sum_const, Finset.card_univ, card_onePoint_zMod_eq_add_one, nsmul_eq_mul]
  push_cast
  rfl

variable {X Y Z L : VecImpCovec a}

theorem eq535 (X Y : VecImpCovec a) : eq63 X Y = eq63 Y X := inner__eq_inner_ _ _

theorem smul_eq_mul11 (s t : ℝ≥0) (X Y : VecImpCovec a) : eq63 (s • X) (t • Y) = s * t * eq63 X Y := inner__smul_eq_inner_ _ _ _ _

theorem smul_eq_mul10 (s : ℝ≥0) (X Y : VecImpCovec a) : eq63 (s • X) Y = s * eq63 X Y := inner__smul_eq_mul_inner_ _ _ _

theorem smul_eq_mul8 (t : ℝ≥0) (X Y : VecImpCovec a) : eq63 X (t • Y) = t * eq63 X Y := inner__smul_eq_mul_inner_2 _ _ _

theorem eq519 (X : VecImpCovec a) : eq63 X X = nrm (X.f 0) ^ 2 := inner__eq_nrm_pow2 _

theorem inner__eq_div (h : ZeroAndZero X Y) (s) : inner_ (X.fn203 s) (Y.fn203 s) = eq63 X Y / 2 := by
  classical
  rw [h.inner__eq_div_sub, ite_eq_left rfl]

theorem inner__eq_sub_div (h : ZeroAndZero X Y) {s t} (hst : s ≠ t) : inner_ (X.fn203 s) (Y.fn203 t) = -eq63 X Y / 2 := by
  classical
  rw [h.inner__eq_div_sub, ite_eq_right hst]

theorem nrm_pow_eq_nrm_pow_div (X : VecImpCovec a) (s) : nrm (X.fn203 s) ^ 2 = eq63 X X / 2 := by
  rw [← inner__eq_nrm_pow2, inner__eq_div X.zeroAnd13]

theorem struct58 (h : ZeroAndZero X Y) {s t} (hst : s ≠ t) : Struct39 (Y.fn203 s) (Y.fn203 t) (X.fn203 s) :=
  ((Y.opposite13 hst).eq_pred_iff _).1 (h.pred_pred hst).1

theorem dist_pow_eq_div (h : ZeroAndZero X Y) (s) :
    dist (X.fn203 s) (Y.fn203 s) ^ 2 = (eq63 X X + eq63 Y Y - 2 * eq63 X Y) / 2 := by
  rw [dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_div, nrm_pow_eq_nrm_pow_div, inner__eq_div h]
  ring

theorem dist_eq_dist14 (h : ZeroAndZero X Y) (s t) : dist (X.fn203 s) (Y.fn203 s) = dist (X.fn203 t) (Y.fn203 t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_div h, dist_pow_eq_div h]

variable [Algebra (ZMod p) K]

def fn225 (X : VecImpCovec a) (v : OnePoint K) : M.F := X.fn203 (Function.invFun (ptEmb p) v)

theorem ptEmb_eq (X : VecImpCovec a) (s) : fn225 X (ptEmb p s) = X.fn203 s := by
  rw [fn225, Function.leftInverse_invFun (ptEmb p).injective]

variable [Infinite K] [CharP K p] [PerfectRing K p]

def aux46 (X : VecImpCovec a) : CurveReduction p M := zero7 p (Finset.univ.map (ptEmb p)) (fn225 X)

def wdeg (X : VecImpCovec a) (η : CurveReduction p M) : ℝ := DefEqEq.sum3 (Finset.univ.map (ptEmb p)) (fn225 X) η

theorem wdeg_eq (X : VecImpCovec a) (η : CurveReduction p M) : wdeg X η = ∑ s, DefEqEq.eqEq3 (ptEmb p s) (X.fn203 s) η - η.fn179 := by
  simp only [wdeg, DefEqEq.sum3, Finset.sum_map, ptEmb_eq]

theorem aux_eq_star_one (X : VecImpCovec a) (t) : (aux46 X).eq20 t = X.star 1 t := by
  simp only [aux46, zero_eq_frobLimit, VecImpCovec.star, field19, _root_.one_smul]
  rfl

theorem nrm_eq3 (X : VecImpCovec a) : nrm (aux46 X) = X.S := by
  rw [S, ← aux_eq_star_one, DefEqEq.nrm_eq_nrm14]

theorem leInner_map_ptEmb_aux (X : VecImpCovec a) : DefEqEq.LeInner_ (Finset.univ.map (ptEmb p)) (fn225 X) (aux46 X) := leInner_zero2 p _ _

theorem le274 (X : VecImpCovec a) {η : CurveReduction p M} (h : η.NeDefDefEq) : wdeg X η ≤ inner_ η (aux46 X) := (leInner_map_ptEmb_aux X).le η h

theorem wdeg_aux_eq_pow (X : VecImpCovec a) : wdeg X (aux46 X) = X.S ^ 2 := by
  rw [← nrm_eq3]; exact (leInner_map_ptEmb_aux X).eq

theorem pow_sub_pow_sub2 {R : VecImpCovec a} (h : ZeroAndZero X R) : X.S ^ 2 - R.S ^ 2 - 2 * (wdeg X (aux46 R) - wdeg R (aux46 R)) ≤
    2 * ((p + 1) * dist (X.fn203 OnePoint.infty) (R.fn203 OnePoint.infty)) ^ 2 := by
  have h₁ := ((leInner_map_ptEmb_aux R).pow_sub_pow_sub2 (leInner_map_ptEmb_aux X)).2
  have h₂ : ∑ v ∈ Finset.univ.map (ptEmb p), dist (fn225 R v) (fn225 X v) =
      (p + 1) * dist (X.fn203 OnePoint.infty) (R.fn203 OnePoint.infty) := by
    simp only [Finset.sum_map, ptEmb_eq]
    rw [← sum_eq_sum3]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm, dist_eq_dist14 h]
  rwa [h₂, nrm_eq3, nrm_eq3] at h₁

end CoreLib.ModP.AbcSetup
