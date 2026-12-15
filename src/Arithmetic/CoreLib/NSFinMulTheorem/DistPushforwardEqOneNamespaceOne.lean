module

public import Arithmetic.CoreLib.NSFinMulTheorem.SubSumFieldTheorem
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSFinMulTheorem
open MetricCone GlobalSystem ProjLine LatticeSystem.Sub
variable {A : GlobalSystem} {k : ℕ} (E : Data2FinImpMatrixFin A k) {P : Nat.Primes} {E' E'' : Data2 (A.res P).M k}

theorem eq_e'' (h : E.EqCastMatAnd P E') (h' : E.EqCastMatAnd P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem eqAdd_eq_eqAdd (h : E.EqCastMatAnd P E') : E'.eq_add = E.eq_add := by rw [Data2.eq_add, h.2.2, Data2.eq_add]

theorem pred_oneNamespace (h : E.EqCastMatAnd P E') {p : ℤ × ℤ} (hp : E'.Pred49 (p.1, p.2)) : E.Pred49 (oneNamespaceGlobalSystem p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [oneNamespaceGlobalSystem, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.field40 v 0 0 * p.1 + E.field40 v 0 1 * p.2 = 0 := by
      simp only [Data2.mulSum, E.cast, oneNamespaceGlobalSystem, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data2.mulSum, h.1] using congrArg (Int.cast : ℤ → AlgebraicClosureZModOne P) int

def sub5 (E' : Data2 (A.res P).M k) (e : ℕ) : ℝ := FinSystem.dimOf (E'.fn138 e) - FinSystem.dimOf (E.fn138 e)

theorem zero_le_sub (h : E.EqCastMatAnd P E') (e : ℕ) : 0 ≤ sub5 E E' e :=
  sub_nonneg.2 (A.fintypeSubDimOfEq P (E.fn138 e) ▸ FinSystem.dimOf_le_dimOf2 (red_le E h e))

open Classical in
def fn198 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.EqCastMatAnd P E' then ∑ j ∈ Finset.range (2 * E.eq_add), sub5 E h.choose (j + 1) else 0

theorem eq_sum_mem_range_mul_eqAdd_sub (h : E.EqCastMatAnd P E') : fn198 E P = ∑ j ∈ Finset.range (2 * E.eq_add), sub5 E E' (j + 1) := by
  have ex : ∃ E', E.EqCastMatAnd P E' := ⟨E', h⟩
  rw [fn198, dite_eq_left ex, eq_e'' E ex.choose_spec h]

theorem zero_le44 (P : Nat.Primes) : 0 ≤ fn198 E P := by
  rw [fn198]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => zero_le_sub E h.choose_spec _, le_rfl]

theorem le_mul17 (d : DegreeFn A) (P : Nat.Primes) :
    fn198 E P ≤ ∑ j ∈ Finset.range (2 * E.eq_add), A.relInclOfMapCastMatInclOf P (subSumFieldTheorem E (j + 1)) (fn245 E (j + 1)) := by
  rw [fn198]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => dimOf_sub_dimOf_le_relIncl_subSum E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem nrm_pow_eq_nrm_pow_add_mul (h : E.EqCastMatAnd P E') {p : ℚ × ℚ} {p' : AlgebraicClosureZModOne P × AlgebraicClosureZModOne P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    nrm (E'.eqGtTheoremPred.eq20 p') ^ 2 = nrm (E.eqGtTheoremPred.eq20 p) ^ 2 + 2 * fn198 E P := by
  have below := E.sum_mem_range_mul_eqAdd_dimOf_add hp
  have above := E'.sum_mem_range_mul_eqAdd_dimOf_add hp'
  simp only [eqAdd_eq_eqAdd E h, h.2.1, pushforwardEq_average_eq_average, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [eq_sum_mem_range_mul_eqAdd_sub E h, sub5, Finset.sum_sub_distrib]
  linarith

theorem rel_map2 (h : E.EqCastMatAnd P E') (p : ℤ × ℤ) (e : ℕ) :
    ModularVal.rel ((E'.fn138 e).map (binaryMonomials ((p.1 : AlgebraicClosureZModOne P), (p.2 : AlgebraicClosureZModOne P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.fn138 e).map (binaryMonomials (oneNamespaceGlobalSystem p) e))) ≤ sub5 E E' e := by
  have low := (A.field87 P (binaryMonomials p e) (E.fn138 e)).1
  rw [show castMat ℚ (binaryMonomials p e) = binaryMonomials (oneNamespaceGlobalSystem p) e from binaryMonomials_map_eq_binaryMonomials (Int.castRingHom ℚ) p e,
    show castMat (AlgebraicClosureZModOne P) (binaryMonomials p e) = binaryMonomials ((p.1 : AlgebraicClosureZModOne P), (p.2 : AlgebraicClosureZModOne P)) e from
      binaryMonomials_map_eq_binaryMonomials (Int.castRingHom (AlgebraicClosureZModOne P)) p e] at low
  refine (ModularVal.rel_le_rel3 _ low).trans ?_
  rw [← FinSystem.rel_toReal_eq_rel, sub5, ← A.fintypeSubDimOfEq P (E.fn138 e), ← FinSystem.rel_toReal_eq_dimOf (red_le E h e)]
  exact ENNReal.toReal_mono (FinSystem.rel_ne6 _ _) (LatticeSystemRelFintypeSubImp.rel_le_rel6 _ _ _ _)

theorem step_eqAdd_sub_eq {K : Type} [Field K] {M : FinSystem.{0} K} (D : Data2 M k) {p : K × K} (hp : D.Pred49 p) (j : ℕ) :
    (D.eq20 p).step (D.eq_add - j) = (D.fn138 (j + 1)).map (binaryMonomials p (j + 1)) := by
  have idx : D.fn248 (D.eq_add - j) = j + 1 := by
    rw [Data2.fn248, show (D.eq_add - j : ℝ) = ((D.eq_add - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.step_eq_map_binaryMonomials hp]
  exact congrArg (fun e => (D.fn138 e).map (binaryMonomials p e)) idx

theorem dist_pushforwardEq_oneNamespace_one (h : E.EqCastMatAnd P E') {p : ℤ × ℤ} (hp' : E'.Pred49 (p.1, p.2)) :
    dist (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem p))) (E'.eq20 (p.1, p.2)) ^ 2 ≤ 4 * E.eq_add * fn198 E P := by
  have hp := pred_oneNamespace E h hp'
  have hx : StepEqStep (E'.eq20 (p.1, p.2)) 1 E.eq_add :=
    stepEq_one_iff_integralIn.2 (eqAdd_eq_eqAdd E h ▸ E'.eq502 hp' ▸ E'.integralIn13 hp'.1)
  have hy : StepEqStep (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem p))) 1 E.eq_add :=
    stepEq_pushforwardEq P (stepEq_one_iff_integralIn.2 (E.eq502 hp ▸ E.integralIn13 hp.1))
  have mean : (E'.eq20 (p.1, p.2)).average = (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem p))).average := by
    rw [pushforwardEq_average_eq_average, ← E.eq502 hp, ← E'.eq502 hp', E.average_eq_sum_average hp.1, E'.average_eq_sum_average hp'.1]
    simp only [h.2.1, pushforwardEq_average_eq_average]
  have l1 : ∫ a, ModularVal.rel ((E'.eq20 (p.1, p.2)).step a) ((A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem p))).step a) ≤ fn198 E P := by
    rw [integral_eq_mul_sum one_pos (r := E.eq_add) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ModularVal.rel2 (by rw [hy.aux241.low a (mul_one (E.eq_add : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ModularVal.rel2 (by rw [hx.2.2 a (mul_one (E.eq_add : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_mem_ioc_sub_eq_sum_mem2 _ fun a => ModularVal.rel ((E'.eq20 (p.1, p.2)).step a) ((A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem p))).step a), eq_sum_mem_range_mul_eqAdd_sub E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [pushforwardEq_step_eq_red, step_eqAdd_sub_eq E.toData2 hp, ← eqAdd_eq_eqAdd E h, step_eqAdd_sub_eq E' hp']
    exact rel_map2 E h p _
  have law := (RFiltration.dist_pow_le_mul_integral_abs_one hx.aux241 hy.aux241).1
  rw [RFiltration.integral_abs_one_sub mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.eq_add.cast_nonneg (α := ℝ))]

end NSFinMulTheorem
end CoreLib
