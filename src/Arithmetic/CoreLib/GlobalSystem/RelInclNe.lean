module

public import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.NSBotEqZero.RelPowMapEq
import Arithmetic.CoreLib.HasSumPrimesEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
variable {A : GlobalSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open LatticeSystem LatticeSystem.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem castMat_one_matrix_eq_one2 [DecidableEq ι] : castMat R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem castMat_mul_eq_castMat_mul_castMat2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castMat R (s * t) = castMat R s * castMat R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem castMat_eqOne_eq_eqOne2 (f : κ → ι) : castMat R (eqOneZeroTheoremCommRing ℤ f) = eqOneZeroTheoremCommRing R f := eqOne_map_eq_eqOne (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem castMat_eqOne_transpose_eq (f : κ → ι) : castMat R (eqOneZeroTheoremCommRing ℤ f).transpose = (eqOneZeroTheoremCommRing R f).transpose := by
  rw [← castMat_eqOne_eq_eqOne2 R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem eqOne_eq_eqOne_symm (e : ι ≃ κ) : eqOneZero R e = eqOneZeroTheoremCommRing R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [eqOneZero, eqOneZeroTheoremCommRing, h, e.eq_symm_apply]
end Cast
private theorem aux_mul_eq_aux2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux23 (s * t) S = aux23 s (aux23 t S) := by
  rw [aux23, castMat_mul_eq_castMat_mul_castMat2, ← Sub.map_eq_map_mul]
private theorem boxProd_eq {K : Type} [Field K] {M : FinSystem.{0} K} (U : ι → M.Sub Unit) :
    ProjLine.boxProd U = Finset.univ.inf fun j => (U j).pullback (eqOneZeroTheoremCommRing K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem memAnd3 (S : A.M.Sub ι) : (A.pl ℓ).T.MemAndLe (A.inclOf ℓ S) := (A.fintypeSubMemAnd ℓ S).1
private theorem inclOf_mem_unit (S : A.M.Sub ι) : A.inclOf ℓ S ∈ (A.pl ℓ).T.C ι := (memAnd3 ℓ S).1
private theorem inclOf_le (S : A.M.Sub ι) : A.inclOf ℓ S ≤ (A.pl ℓ).T.o.pow ι := (memAnd3 ℓ S).2.1
theorem inclOf_top_eq : A.inclOf ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  NSBotEqZero2.eq281 (memAnd3 ℓ ⊤) NSBotEqZero2.memAnd_pow_pow (inclOf_le ℓ ⊤) (by
    rw [(A.fintypeSubMemAnd ℓ ⊤).2, NSBotEqZero2.pow_eq_card, FinSystem.dimOf_top_sub_eq, A.mass, mul_one])
theorem inclOf_bot_eq_bot : A.inclOf ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (NSBotEqZero2.eq281 NSBotEqZero2.memAnd_bot_sub_bot_sub (memAnd3 ℓ ⊥) bot_le (by rw [(A.fintypeSubMemAnd ℓ ⊥).2, NSBotEqZero2.bot_eq_zero, FinSystem.dimOf_bot_sub_eq])).symm
theorem inclOf_eq_inclOf3 (S S' : A.M.Sub ι) : A.inclOf ℓ (S ⊓ S') = A.inclOf ℓ S ⊓ A.inclOf ℓ S' := by
  classical
  simpa only [castMat_one_matrix_eq_one2, pullback_one_matrix_eq] using A.field68 ℓ 1 S S'
theorem inclOf_botEq_eq_inclOf (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.inclOf ℓ (botEq t S) = A.inclOf ℓ S ⊓ LatticeSystem.Sub.pullback t ⊥ := by
  rw [A.field68, inclOf_bot_eq_bot]
private theorem inclOf_inf_eq_gt {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.inclOf ℓ (s.inf fun j => (S j).pullback (castMat ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.inclOf ℓ (S j)).pullback (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inclOf_top_eq ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.field68, ih, inf_assoc, inf_comm (s.inf _)]
theorem inclOf_piProd_sub_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.inclOf ℓ (LatticeSystem.Sub.piProd S : A.M.Sub (ι × J)) = LatticeSystem.Sub.piProd fun j => A.inclOf ℓ (S j) := by
  have h := inclOf_inf_eq_gt ℓ Finset.univ (fun j => eqOneZeroTheoremCommRing ℤ fun i : ι => (i, j)) S
  simp only [castMat_eqOne_eq_eqOne2, ← piProd_eq_inf_eq_gt_pullback_eqOne] at h
  rw [h, inf_eq_right]
  exact fun x hx => mem_one_iff_eq_gt_mem.2 fun p => mem_one_iff_eq_gt_mem.1 (inclOf_le ℓ (S p.2) (mem_piProd_one_iff_eq_gt.1 hx p.2)) p.1
open Classical in
theorem inclOf_boxProd_eq_inf (U : ι → A.M.Sub Unit) : A.inclOf ℓ (ProjLine.boxProd U) =
    Finset.univ.inf fun j => (A.inclOf ℓ (U j)).pullback fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := inclOf_inf_eq_gt ℓ Finset.univ (fun j : ι => eqOneZeroTheoremCommRing ℤ fun _ : Unit => j) U
  simp only [castMat_eqOne_eq_eqOne2] at h
  rw [boxProd_eq, h]
  refine inf_eq_right.2 fun x hx => mem_one_iff_eq_gt_mem.2 fun j => ?_
  have := inclOf_le ℓ (U j) (mem_pullback_eqOne_one.1 (mem_inf_one_iff.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit_eq2] at this
theorem inclOf_aux_eq_inclOf [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.inclOf ℓ (aux23 t S) = (A.inclOf ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.field76 ℓ t S)
  have h' : castMat ℚ s * castMat ℚ t = 1 := by rw [← castMat_mul_eq_castMat_mul_castMat2, h, castMat_one_matrix_eq_one2]
  have e : (1 - castMat ℚ t * castMat ℚ s) = castMat ℚ (1 - t * s) := by
    rw [← castMat_mul_eq_castMat_mul_castMat2, ← castMat_one_matrix_eq_one2 ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [aux23, map_eq_pullback_one h', map_eq_pullback_one h, A.field68, e, ← top_inf_eq (Sub.pullback _ ⊥), inclOf_botEq_eq_inclOf]
  exact inf_le_inf_right _ inf_le_right
theorem rel_inclOf_map_powerOf (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.inclOf ℓ S).map t) ((A.pl ℓ).T.powerOf ϑ ((A.inclOf ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FinSystem.dimOf (aux23 t S)) := by
  have e := NSBotEqZero2.rel_map_powerOf_map t (memAnd3 ℓ S) (inclOf_botEq_eq_inclOf ℓ t S ▸ memAnd3 ℓ (botEq t S)) h
  rw [← inclOf_botEq_eq_inclOf, (A.fintypeSubMemAnd ℓ S).2, (A.fintypeSubMemAnd ℓ _).2, FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FinSystem.zero_le_dimOf _)) (mul_nonneg h (FinSystem.zero_le_dimOf _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem relIncl_mul_eq_relIncl [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : aux23 t S = ⊤) :
    A.relInclOfMap ℓ (p * t) S = A.relInclOfMap ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (castMat ℚ p).det := by
    rw [castMat, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : aux23 (p * t) S = ⊤ := by
    rw [aux_mul_eq_aux2, hS]
    exact Sub.top_sub_map_eq (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.inclOf ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.field76 ℓ t S).trans (inclOf_le ℓ _)
  unfold aux23 at hS hS'
  rw [relInclOfMap, relInclOfMap, hS, hS', inclOf_top_eq, ← Sub.map_eq_map_mul,
    NSBotEqZero2.rel_pow_map_eq_rel_pow_map A ℓ hp ((A.pl ℓ).T.fintypeMatrixMemMapMem t _ (inclOf_mem_unit ℓ S)) hle, NSBotEqZero2.rel_pow_map_eq A ℓ hp, add_comm]

theorem relIncl_eq_zero [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.relInclOfMap ℓ t S = 0 := 
  (A.pl ℓ).T.rel2 (inclOf_aux_eq_inclOf ℓ h S).le
theorem relIncl_mul_add_rel (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.relInclOfMap ℓ (s * t) S + (A.pl ℓ).T.rel (A.inclOf ℓ (botEq s (aux23 t S))) ((A.inclOf ℓ (botEq (s * t) S)).map t) =
      A.relInclOfMap ℓ s (aux23 t S) + A.relInclOfMap ℓ t S := by
  have hXY : (A.inclOf ℓ S).map t ≤ A.inclOf ℓ (aux23 t S) := A.field76 ℓ t S
  have hK : A.inclOf ℓ (aux23 t S) ⊓ Sub.pullback s ⊥ ⊓ (A.inclOf ℓ S).map t = (A.inclOf ℓ S ⊓ Sub.pullback (s * t) ⊥).map t := by
    rw [← Sub.pullback_eq_pullback_mul, pullback_map_eq_map, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.relInclOfMap ℓ (s * t) S = A.relInclOfMap ℓ s (aux23 t S) +
      (A.pl ℓ).T.rel ((A.inclOf ℓ (aux23 t S)).map s) (((A.inclOf ℓ S).map t).map s) := by
    rw [relInclOfMap, castMat_mul_eq_castMat_mul_castMat2, ← Sub.map_eq_map_mul, ← Sub.map_eq_map_mul]
    exact (A.pl ℓ).T.rel_add (Sub.map_le_map2 s hXY) (A.field76 ℓ s (aux23 t S))
  have h₂ := (A.pl ℓ).T.rel_eq_rel_map s hXY
  rw [← (A.pl ℓ).T.fintypeSubRelEqRel (_ ⊓ _), hK] at h₂
  rw [h₁, inclOf_botEq_eq_inclOf, inclOf_botEq_eq_inclOf, add_assoc, ← h₂]
  rfl
theorem relIncl_mul_le_relIncl (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.relInclOfMap ℓ (s * t) S ≤ A.relInclOfMap ℓ s (aux23 t S) + A.relInclOfMap ℓ t S := 
  le_self_add.trans (relIncl_mul_add_rel ℓ s t S).le
theorem relIncl_smul_eq_relIncl {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.relInclOfMap ℓ (q • t) S = A.relInclOfMap ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FinSystem.dimOf (aux23 t S)) := by
  classical
  have e : castMat ℚ (q • t) = (q : ℚ) • castMat ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.fintypeMatrixMemMapMem t _ (inclOf_mem_unit ℓ S)
  have e' : (A.inclOf ℓ S).map (q • t) = (A.pl ℓ).T.powerOf (padicValInt ℓ q) ((A.inclOf ℓ S).map t) := by
    rw [← A.fn87 ℓ _ hC q hq, Sub.map_eq_map_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [relInclOfMap, e, map_smul_eq_map2 (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (map_smul_le_map q t _) (A.field76 ℓ t S), e', rel_inclOf_map_powerOf ℓ t S (Nat.cast_nonneg _), relInclOfMap]
theorem relIncl_fromBlocks_zero_aux {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.relInclOfMap ℓ (Matrix.fromBlocks t 0 0 t') (aux51 S S') = A.relInclOfMap ℓ t S + A.relInclOfMap ℓ t' S' := by
  have e : castMat ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (castMat ℚ t) 0 0 (castMat ℚ t') := by
    simp [castMat, Matrix.fromBlocks_map]
  rw [relInclOfMap, e, oplus_map_fromBlocks_zero, A.fintypeSub2, A.fintypeSub2, oplus_map_fromBlocks_zero, LatticeSystemRelFintypeSubImp.rel_oplus_eq_rel, relInclOfMap, relInclOfMap]
theorem relIncl_submatrix_symm_aux {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.relInclOfMap ℓ (t.submatrix f.symm e.symm) (aux21 e S) = A.relInclOfMap ℓ t S := by
  classical
  have he : eqOneZeroTheoremCommRing ℤ e * eqOneZeroTheoremCommRing ℤ e.symm = 1 := by ext; simp [eqOne_mul_eq_submatrix, eqOneZeroTheoremCommRing, Matrix.one_apply, eq_comm]
  have hf : eqOneZeroTheoremCommRing ℤ f * eqOneZeroTheoremCommRing ℤ f.symm = 1 := by ext; simp [eqOne_mul_eq_submatrix, eqOneZeroTheoremCommRing, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * eqOneZeroTheoremCommRing ℤ e.symm = eqOneZeroTheoremCommRing ℤ f.symm * t := by
    rw [eqOne_mul_eq_submatrix f.symm]
    ext; simp [eqOneZeroTheoremCommRing, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : aux23 (t.submatrix f.symm e.symm) (aux23 (eqOneZeroTheoremCommRing ℤ e.symm) S) = aux23 (eqOneZeroTheoremCommRing ℤ f.symm) (aux23 t S) := by
    rw [← aux_mul_eq_aux2, hc, aux_mul_eq_aux2]
  have h₂ := inclOf_aux_eq_inclOf ℓ he S
  have h₃ := inclOf_aux_eq_inclOf ℓ hf (aux23 t S)
  unfold aux23 at h₁ h₂ h₃
  rw [relInclOfMap, aux21, eqOne_eq_eqOne_symm, ← castMat_eqOne_eq_eqOne2, h₁, h₂, h₃, Sub.map_eq_map_mul, hc, ← Sub.map_eq_map_mul, LatticeSystemRelFintypeSubImp.rel_map_eq_rel3 _ hf,
    relInclOfMap]
theorem relIncl_app_eq_relIncl (g : RenamingGroup CoordIdx) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.relInclOfMap ℓ t ((A.act.hom g).app ι S) = A.relInclOfMap ℓ t S := by
  rw [relInclOfMap, ← (A.act.hom g).fintypeMatrix2, ← A.fintypeSubSysAction, ← A.fintypeSubSysAction, ← (A.sysActionRenamingGroupCoordIdx ℓ).map g t _ (inclOf_mem_unit ℓ S),
    (A.sysActionRenamingGroupCoordIdx ℓ).rel g _ (inclOf_mem_unit ℓ _) _ ((A.pl ℓ).T.fintypeMatrixMemMapMem t _ (inclOf_mem_unit ℓ S)), relInclOfMap]
theorem relIncl_eq_relIncl_fromCols [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.relInclOfToReal ℓ S S' = A.relInclOfMapCastMatInclOf ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux51 S S') := by
  have e : castMat ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [castMat, Matrix.fromCols_map, ← castMat, castMat_one_matrix_eq_one2]
  rw [relInclOfMapCastMatInclOf, e, oplus_map_fromCols_eq, A.fintypeSub2, oplus_map_fromCols_eq, relInclOfToReal]
  simp only [Sub.map_one_matrix_eq]
theorem relIncl_eq_relIncl_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.relInclOfMapCastMatInclOf ℓ t S = (A.relInclOfMap ℓ t S).toReal := rfl
theorem relIncl_ne {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.sumPrimesOfReal t S ≠ ∞) : A.relInclOfMap ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem ofReal_log_mul_relIncl (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.relInclOfMap ℓ t S).toReal = Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), relIncl_eq_relIncl_toReal]
theorem eq369 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.sumPrimesOfReal t S ≠ ∞) : A.fn119 t S = (A.sumPrimesOfReal t S).toReal := by
  rw [sumPrimesOfReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), fn119]
  simp only [ofReal_log_mul_relIncl]
theorem summable_primes_eq_gt_log_mul_relIncl {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.sumPrimesOfReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ t S := by
  simpa only [ofReal_log_mul_relIncl] using ENNReal.summable_toReal h
theorem sumPrimes_smul_eq_sumPrimes {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.sumPrimesOfReal (q • t) S = A.sumPrimesOfReal t S + ENNReal.ofReal (FinSystem.dimOf (aux23 t S) * Real.log |(q : ℝ)|) := by
  have hsum := (hasSum_primes_eq_gt q).mul_left (FinSystem.dimOf (aux23 t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ FinSystem.dimOf (aux23 t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (FinSystem.zero_le_dimOf _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, sumPrimesOfReal, sumPrimesOfReal, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [relIncl_smul_eq_relIncl ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem red_top_sub_eq : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  FinSystem.eq282 le_top (by rw [A.fintypeSubDimOfEq, FinSystem.dimOf_top_sub_eq, FinSystem.dimOf_top_sub_eq, A.mass, (A.res P).mass])
theorem red_bot_sub_eq : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (FinSystem.eq282 bot_le (by rw [A.fintypeSubDimOfEq, FinSystem.dimOf_bot_sub_eq, FinSystem.dimOf_bot_sub_eq])).symm
private theorem red_map_castMat_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (castMat ℚ t) ≤ S') :
    (A.red P S).map (castMat _ t) ≤ A.red P S' := (A.field87 P t S).1.trans ((A.red P).monotone h)
theorem red_boxProd_eq_boxProd (U : ι → A.M.Sub Unit) : A.red P (ProjLine.boxProd U) = ProjLine.boxProd fun j => A.red P (U j) := by
  classical
  rw [boxProd_eq, boxProd_eq]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_eq_gt_pullback _ _ (sum_eqOne_unit_eq _ ι) fun j => ?_)
  · rw [← castMat_eqOne_eq_eqOne2]
    exact map_le_iff_le.1 (red_map_castMat_le P (map_le_iff_le.2 (castMat_eqOne_eq_eqOne2 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← castMat_eqOne_transpose_eq]
    exact red_map_castMat_le P (castMat_eqOne_transpose_eq ℚ _ ▸ map_eqOne_eq_gt_transpose_le_inf U j)
theorem red_piProd_sub_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (LatticeSystem.Sub.piProd S : A.M.Sub (ι × J)) = LatticeSystem.Sub.piProd fun j => A.red P (S j) := by
  classical
  rw [piProd_eq_inf_eq_gt_pullback_eqOne fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_eq_gt_pullback _ _ (sum_eqOne_eq_gt _ ι J) fun j => ?_)
  · rw [← castMat_eqOne_eq_eqOne2, piProd_eq_inf_eq_gt_pullback_eqOne]
    exact map_le_iff_le.1 (red_map_castMat_le P (map_le_iff_le.2 (castMat_eqOne_eq_eqOne2 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← castMat_eqOne_transpose_eq]
    exact red_map_castMat_le P (castMat_eqOne_transpose_eq ℚ _ ▸ map_eqOne_eq_gt S j)
theorem red_pullback_castMat_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.pullback (castMat ℚ t)) ≤ A.red P S ⊓ (A.red P S').pullback (castMat _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_iff_le.1 (red_map_castMat_le P (map_le_iff_le.2 inf_le_right)))
theorem spread_red_aux_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.relInclOfMap P t S ≠ ∞) :
    ModularVal.spread (A.red P (aux23 t S)) (X.map (castMat _ t) : (A.res P).M.Sub κ) +
      ModularVal.spread (A.red P (botEq t S)) (X ⊓ LatticeSystem.Sub.pullback (castMat _ t) ⊥) ≤
    ModularVal.spread (A.red P S) X + 2 * A.relInclOfMapCastMatInclOf P t S := by
  obtain ⟨hle, hrel⟩ := A.field87 P t S
  have h6 : A.red P (botEq t S) ≤ A.red P S ⊓ Sub.pullback (castMat _ t) ⊥ := red_bot_sub_eq (ι := κ) P ▸ red_pullback_castMat_le P t S ⊥
  have h₁ : ModularVal.spread (A.red P (aux23 t S)) ((A.red P S).map (castMat _ t) : (A.res P).M.Sub κ) ≤ A.relInclOfMapCastMatInclOf P t S := by
    rw [FinSystem.spread_eq_sub hle, ← FinSystem.rel_toReal_eq_dimOf hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : ModularVal.spread (A.red P (botEq t S)) (A.red P S ⊓ Sub.pullback (castMat _ t) ⊥) =
      ModularVal.spread (A.red P (aux23 t S)) ((A.red P S).map (castMat _ t) : (A.res P).M.Sub κ) := by
    have e := FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) S
    have e' := FinSystem.dimOf_eq_dimOf_map (castMat _ t) (A.red P S)
    rw [ModularVal.spread_eq_spread2, FinSystem.spread_eq_sub h6, FinSystem.spread_eq_sub hle, A.fintypeSubDimOfEq, A.fintypeSubDimOfEq]
    rw [A.fintypeSubDimOfEq] at e'
    linarith
  have h₃ := FinSystem.spread_map_sub_map_add_spread_pullback (castMat _ t) (A.red P S) X
  have h₄ := ModularVal.le_add18 (A.red P (aux23 t S)) ((A.red P S).map (castMat _ t) : (A.res P).M.Sub κ)
    (X.map (castMat _ t))
  have h₅ := ModularVal.le_add18 (A.red P (botEq t S)) (A.red P S ⊓ Sub.pullback (castMat _ t) ⊥)
    (X ⊓ Sub.pullback (castMat _ t) ⊥)
  linarith

end GlobalSystem
end CoreLib
