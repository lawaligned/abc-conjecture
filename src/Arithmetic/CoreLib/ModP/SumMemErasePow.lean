module

public import Arithmetic.CoreLib.ModP.NrmStarOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAnd3
open MetricCone Convexity ProjLine

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {x y z : X} {n : ℝ}
theorem le_inner_3 (hx : nrm x ^ 2 = n) (hxy : inner_ x y = 0) : n ≤ inner_ x (x ⊞₂ y) := by
  have := inner__add_inner__inner_ x x y
  rwa [inner__eq_nrm_pow2, hx, hxy, add_zero] at this
theorem nrm_pow_eq_nrm_pow_nrm (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hxy : inner_ x y = 0) :
    nrm (x ⊞₂ y) ^ 2 = 2 * n := by rw [nrm_pow_eq_nrm_pow_add_nrm, hx, hy, hxy]; ring
theorem nrm_eq_nrm3 (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hz : nrm z ^ 2 = n) (hxy : inner_ x y = 0)
    (hxz : inner_ x z = 0) : nrm (x ⊞₂ y) = nrm (x ⊞₂ z) :=
  (sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [nrm_pow_eq_nrm_pow_nrm hx hy hxy, nrm_pow_eq_nrm_pow_nrm hx hz hxz])
theorem inner__le (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hz : nrm z ^ 2 = n) (hxy : inner_ x y = 0)
    (hxz : inner_ x z = 0) : inner_ (x ⊞₂ y) z ≤ n := by
  have h₁ := inner__add_inner__inner_ (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm (x ⊞₂ y) (x ⊞₂ z))
  rw [← nrm_eq_nrm3 hx hy hz hxy hxz, ← pow_two, nrm_pow_eq_nrm_pow_nrm hx hy hxy] at h₂
  have h₃ := le_inner_3 hx hxy
  rw [inner__eq_inner_] at h₃
  linarith
theorem eq289 (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hz : nrm z ^ 2 = n) (hxy : inner_ x y = 0)
    (hxz : inner_ x z = 0) (h : n ≤ inner_ (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine eq298 (nrm_eq_nrm3 hx hy hz hxy hxz).le ?_
  have h₃ := le_inner_3 hx hxy
  rw [inner__eq_inner_] at h₃
  rw [nrm_pow_eq_nrm_pow_nrm hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K}
theorem card_onePoint_zMod_eq_add_one : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem and14 (z : OnePoint (ZMod p) → M.F) : ∃ h : CurveReduction p M, h.NeDefDefEq ∧ nrm h = fn233 z ∧
    fn233 z ^ 2 = ∑ s, DefEqEq.eqEq3 (ptEmb p s) (z s) h - h.fn179 := by
  classical
  have H := leInner_zero2 p (Finset.univ.map (ptEmb (K := K) p)) fun v => z (Function.invFun (ptEmb p) v)
  refine ⟨_, H.fin, nrm_zero_eq_nrm p _ _ OnePoint.infty, ?_⟩
  rw [fn233, field19, ← nrm_zero_eq_nrm, ← H.eq, DefEqEq.sum3, Finset.sum_map]
  simp only [Function.leftInverse_invFun (ptEmb (K := K) p).injective _]

theorem sum_mem_erase_pow [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (fn233 z ^ 2 - fn233 z * nrm ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, h6⟩ := and14 z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        card_onePoint_zMod_eq_add_one]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := eqEq_add_eqEq_sub p ((ptEmb (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at h6
  have node : ∀ s, inner_ h (DefEqEq.fn274 _ (z a ⊞₂ z b)) + c * DefEqEq.eqEq3 (ptEmb p s) (z s) h ≤
      fn233 z * nrm ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := DefEqEq.inner__le_inner_6 h (DefEqEq.fn274 _ (z a ⊞₂ z b)) (ptEmb p s)
    have h₂ := mul_le_mul_of_nonneg_left (DefEqEq.eqEq_le_inner_ h (ptEmb p s) (z s)) c.coe_nonneg
    have h₃ := inner__add_inner__inner_ (h.eq20 (ptEmb p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm (h.eq20 (ptEmb p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [DefEqEq.eq556] at h₁
    rw [inner__smul_eq_mul_inner_2, inner__eq_inner_ _ (z s)] at h₃
    rw [DefEqEq.nrm_eq_nrm14, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [h6]
  linarith

theorem eq126 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, nrm (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → inner_ (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ fn233 z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (struct3 : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ fn233 z := zero_le_nrm _
  have sq : ∀ t, nrm ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * inner_ (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_nrm (hn a) (hn b) (h0 a b hab), nrm_smul_eq_mul_nrm, mul_pow, hn, inner__smul_eq_mul_inner_2, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ fn233 z ^ 2 - fn233 z * nrm ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := inner__le (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : nrm ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ fn233 z := by
      refine (sq_le_sq₀ (zero_le_nrm _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [struct3.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (sum_mem_erase_pow z hab hc)
  have h₂ : fn233 z ^ 2 ≤ nrm ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (fn233 z - nrm ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine eq289 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s struct3) ?_
  rw [sq s] at h₂
  nlinarith

end CoreLib.ModP.NSAnd3
