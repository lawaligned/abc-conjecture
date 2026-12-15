module

public import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
public import Arithmetic.CoreLib.StepEqStep.StepEqDivMul
public import Arithmetic.CoreLib.GlobalSystem.AuxSymmEq
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem castMat_mul_castMat_eq {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : castMat R s * castMat R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem castMat_eqOne_eq_eqOne {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : castMat R (eqOneZero ℤ e) = eqOneZero R e := by
  ext k i
  simp [eqOneZero]

theorem eqOne_symm_mul_eqOne {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : eqOneZero ℤ e.symm * eqOneZero ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [eqOneZero, hk.symm]) (by simp)]
  simp [eqOneZero, Matrix.one_apply, eq_comm]

theorem LatticeSystem.Sub.piProd_map_unit_eq {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (LatticeSystem.Sub.piProd U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (LatticeSystem.Sub.eq_piProd_map_unit (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (LatticeSystem.Sub.map_one_matrix_eq _)

namespace GlobalSystem
variable {A : GlobalSystem} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem botEq_eq_bot3 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    botEq t S = ⊥ := by
  rw [botEq, LatticeSystem.Sub.pullback_bot_sub_eq2 (castMat_mul_castMat_eq ℚ h), inf_bot_eq]

theorem inclOf_bot_sub_eq (n : A.X ℓ) : A.inclOfOneDef ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [inclOfOneDef, inclOf_bot_eq_bot, Closed2.limUnder_bot_sub_eq n.pt.2]

theorem inclOf_top_sub_eq {n : A.X ℓ} (hn : (A.pl ℓ).fn269 n = 0) : A.inclOfOneDef ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [inclOfOneDef, inclOf_top_eq, Closed2.limUnder_pow_eq_card n.pt.2, ← Place2.fn269, hn, mul_zero]

theorem inclOf_aux_eq_inclOf_add_inclOf (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.inclOfOneDef ℓ (aux51 S S') n = A.inclOfOneDef ℓ S n + A.inclOfOneDef ℓ S' n := by
  rw [inclOfOneDef, aux51, A.fintypeSub2, Closed2.limUnder_oplus_eq_limUnder (A.fintypeSubMemAnd ℓ S).1 (A.fintypeSubMemAnd ℓ S').1 n.pt.2, inclOfOneDef, inclOfOneDef]

theorem inclOf_aux_eq_inclOf3 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.inclOfOneDef ℓ (aux23 t S) n = A.inclOfOneDef ℓ S n := by
  rw [inclOfOneDef, inclOf_aux_eq_inclOf ℓ h, Closed2.limUnder_map_eq_limUnder h (A.fintypeSubMemAnd ℓ S).1 n.pt.2, inclOfOneDef]

theorem inclOf_aux_eq_inclOf2 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.inclOfOneDef ℓ (aux21 e S) n = A.inclOfOneDef ℓ S n := by
  classical
  rw [← inclOf_aux_eq_inclOf3 ℓ (eqOne_symm_mul_eqOne e) S n, aux23, castMat_eqOne_eq_eqOne]

theorem inclOf_boxProd_eq_sum (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.inclOfOneDef ℓ (ProjLine.boxProd U) n = ∑ j, A.inclOfOneDef ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.inclOfOneDef ℓ (ProjLine.boxProd U) n = ∑ j, A.inclOfOneDef ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := inclOf_aux_eq_inclOf2 ℓ e (ProjLine.boxProd (U ∘ e)) n
    rw [NSActOnCast2.aux_boxProd_eq_boxProd, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [NSActOnCast2.eq250 (ProjLine.boxProd U) ⊥, inclOf_bot_sub_eq, Fintype.sum_empty]
  · have h := inclOf_aux_eq_inclOf2 ℓ (Equiv.optionEquivSumPUnit α) (ProjLine.boxProd U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [NSActOnCast2.aux_boxProd_eq_boxProd, e, NSActOnCast2.boxProd_elim_eq_aux_boxProd, NSActOnCast2.boxProd_unit_eq_gt_eq, inclOf_aux_eq_inclOf_add_inclOf, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem eq_integral_inclOf_step {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).fn269 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.inclOfOneDef ℓ (y.step a) n := by
  simp only [(A.pl ℓ).eq_integral_limUnder_inclOf y hy n hn, inclOfOneDef, A.inclOfEqInclOf]

theorem relIncl_fromCols_one_matrix_one_aux_eq [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.relInclOfMap ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux51 S S') =
      (A.pl ℓ).T.rel (A.inclOf ℓ (S ⊔ S')) (A.inclOf ℓ S ⊔ A.inclOf ℓ S') := by
  have cast : castMat ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [relInclOfMap, aux51, cast, A.fintypeSub2, LatticeSystem.Sub.oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq]

theorem inclOf_add_inclOf_sub (d : DegreeFn A) {S S' : A.M.Sub ι} (hS : A.Struct70 S) (hS' : A.Struct70 S') (n : A.X ℓ) :
    A.inclOfOneDef ℓ S n + A.inclOfOneDef ℓ S' n - A.relInclOfToReal ℓ S S' ≤ A.inclOfOneDef ℓ (S ⊔ S') n + A.inclOfOneDef ℓ (S ⊓ S') n := by
  classical
  have fin := relIncl_ne ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (struct_aux2 hS hS'))
  rw [relIncl_fromCols_one_matrix_one_aux_eq] at fin
  simp only [inclOfOneDef, inclOf_eq_inclOf3]
  exact Closed2.limUnder_add_limUnder_sub (A.fintypeSubMemAnd ℓ S).1 (A.fintypeSubMemAnd ℓ S').1 (A.fintypeSubMemAnd ℓ _).1 ((A.inclOf ℓ).mono.le_map_sup S S') fin n.pt.2

theorem res_rel_red_sup (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.inclOf P (s.sup S)) (s.sup fun j => A.inclOf P (S j)) := by
  have h := (A.field87 P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (LatticeSystem.Sub.piProd fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      castMat R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [red_piProd_sub_eq, inclOf_piProd_sub_eq, cast, cast, LatticeSystem.Sub.piProd_map_unit_eq, LatticeSystem.Sub.piProd_map_unit_eq, LatticeSystem.Sub.piProd_map_unit_eq] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.inclOf P (S j)] using h

theorem stepEq_pushforwardEq (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : StepEqStep y δ R) : StepEqStep (A.pushforwardEqRes P y) δ R :=
  hy.pushforward _ _ _

end GlobalSystem

namespace DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F} {δ R : ℝ}
include d

theorem rel_pushforwardEq_step_mul (hδ : 0 < δ) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (P : Nat.Primes) (i : ℤ) :
    ModularVal.rel ((A.pushforwardEqRes P (y ⊞₂ z)).step (i * δ)) ((A.pushforwardEqRes P y ⊞₂ A.pushforwardEqRes P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.inclOf P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.inclOf P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.rel_inclOf_step_mul hδ r3 r4 hy hz P i
  rw [pushforwardEq_step_eq_red, (stepEq_pushforwardEq P hy).step_eq_step7 hδ (stepEq_pushforwardEq P hz)]
  rw [hy.step_eq_step7 hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (ModularVal.rel_le_rel3 _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [ModularVal.rel, inf_eq_right.2 low, FinSystem.eq_dimOf, FinSystem.eq_dimOf, ← FinSystem.rel_toReal_eq_dimOf low]
  exact ENNReal.toReal_mono fin (res_rel_red_sup P s S)

theorem integral_abs_one_sub_abs_joint_pushforwardEq (hδ : 0 < δ) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂ RFiltration.joint (A.pushforwardEqRes P (y ⊞₂ z)) (A.pushforwardEqRes P y ⊞₂ A.pushforwardEqRes P z) ≤ 2 * A.along P y z := by
  have hw := stepEq_pushforwardEq P ((hy.stepEq_div_mul hδ).box hδ (hz.stepEq_div_mul hδ))
  have hw' := (stepEq_pushforwardEq P (hy.stepEq_div_mul hδ)).box hδ (stepEq_pushforwardEq P (hz.stepEq_div_mul hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [RFiltration.integral_abs_one_sub (by simp only [pushforwardEq_average_eq_average, RFiltration.average_eq_average_add_average]), along_eq_mul_sum_mem_ioc_sub P hδ hy hz,
    integral_eq_mul_sum hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ModularVal.rel2 (by rw [hw'.aux241.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ModularVal.rel2 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.rel_pushforwardEq_step_mul hδ r3 r4 hy hz P i

end DegreeFn
end CoreLib
