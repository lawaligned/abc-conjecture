module

public import Arithmetic.CoreLib.CardMulCard.CastMatFromColsEqFromCols
import Arithmetic.CoreLib.HasSumPrimesEqGt

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace CoreLib
namespace CardMulCard
open GlobalSystem LatticeSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : GlobalSystem} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem relIncl_eq_relIncl (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ pullback (castMat ℚ t - castMat ℚ t') ⊥) :
    A.relInclOfMap ℓ t S = A.relInclOfMap ℓ t' S := by
  have h11 : A.inclOf ℓ S ≤ pullback (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← castMat_sub_eq_castMat, inclOf_botEq_eq_inclOf]
    exact inf_le_right
  rw [relInclOfMap, relInclOfMap, map_eq_map2 h, map_eq_map2 h11]

theorem relIncl_eq_relIncl_fromCols_aux_add_relIncl [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : aux23 t' S' ≤ aux23 t S) :
    A.relInclOfMap ℓ t S = A.relInclOfMap ℓ (fromCols t t') (aux51 S S') +
      A.relInclOfMap ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (botEq (fromCols t t') (aux51 S S')) := by
  have hle : (A.inclOf ℓ S).map t ⊔ (A.inclOf ℓ S').map t' ≤ A.inclOf ℓ (aux23 t S) :=
    sup_le (A.field76 ℓ t S) ((A.field76 ℓ t' S').trans ((A.inclOf ℓ).monotone h))
  have h6 := oplus_pullback_fromCols_bot S S' (castMat ℚ t) (castMat ℚ t')
  rw [inf_eq_left.2 (map_le_iff_le.1 h)] at h6
  rw [relInclOfMap, relInclOfMap, relInclOfMap, inclOf_botEq_eq_inclOf, A.fintypeSub2, oplus_pullback_fromCols_bot, botEq, castMat_fromCols_eq_fromCols, castMat_fromCols_eq_fromCols, castMat_zero_matrix_eq,
    castMat_one_matrix_eq_one2, h6, (A.pl ℓ).T.fintypeSubRelEqRel, ← LatticeSystemRelFintypeSubImp.rel_map_eq_rel_pullback, oplus_map_fromCols_eq, oplus_map_fromCols_eq, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, LatticeSystemRelFintypeSubImp.rel_eq_rel11]

theorem eq455 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.relInclOfMap ℓ t S = A.relInclOfMap ℓ t' S') :
    A.fn119 t S = A.fn119 t' S' := by simp only [fn119, relIncl_eq_relIncl_toReal, h]

theorem eq_zero99 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.relInclOfMap ℓ t S = 0) : A.fn119 t S = 0 := by
  simp [fn119, relIncl_eq_relIncl_toReal, h]

theorem eq_zero82 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.fn119 t S = 0 :=
  eq_zero99 fun ℓ => relIncl_eq_zero ℓ h S

def logSum (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem logSum_eq_gt_add (f g : Nat.Primes → ℝ≥0∞) : logSum (fun ℓ => f ℓ + g ℓ) = logSum f + logSum g := by
  simp only [logSum, mul_add, ENNReal.tsum_add]

theorem sumPrimes_eq_logSum_eq (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.sumPrimesOfReal t S = logSum fun ℓ => A.relInclOfMap ℓ t S := rfl

theorem logSum_eq_gt_padicValInt (q : ℤ) : logSum (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasSum_primes_eq_gt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem zero_le_log_abs2 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : DegreeFn A)
include d

theorem add_eq_logSum_eq (hS : A.Struct70 S) (hS' : A.Struct70 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.fn119 t S + A.fn119 t' S' = (logSum fun ℓ => A.relInclOfMap ℓ t S + A.relInclOfMap ℓ t' S').toReal := by
  rw [logSum_eq_gt_add, eq369 (d.summable t S hS), eq369 (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), sumPrimes_eq_logSum_eq, sumPrimes_eq_logSum_eq]

theorem eq_add12 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.Struct70 X) (hS : A.Struct70 S) (hS' : A.Struct70 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.relInclOfMap ℓ u X = A.relInclOfMap ℓ t S + A.relInclOfMap ℓ t' S') : A.fn119 u X = A.fn119 t S + A.fn119 t' S' := by
  rw [add_eq_logSum_eq d hS hS', eq369 (d.summable u X hX), sumPrimes_eq_logSum_eq, funext h]

theorem smul_eq_add_dimOf_mul_log (hS : A.Struct70 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.fn119 (q • t) S = A.fn119 t S + FinSystem.dimOf (aux23 t S) * Real.log |(q : ℝ)| := by
  rw [eq369 (d.summable _ S hS), eq369 (d.summable t S hS), sumPrimes_smul_eq_sumPrimes hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (FinSystem.zero_le_dimOf _) (zero_le_log_abs2 q))]

theorem mul_eq_add_log_abs_det_abs [DecidableEq κ] (hS : A.Struct70 S) {t : Matrix κ ι ℤ} (ht : aux23 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.fn119 (p * t) S = A.fn119 t S + Real.log |(p.det : ℝ)| := by
  rw [eq369 (d.summable _ S hS), eq369 (d.summable t S hS), sumPrimes_eq_logSum_eq, funext fun ℓ => relIncl_mul_eq_relIncl ℓ hp ht,
    logSum_eq_gt_add, logSum_eq_gt_padicValInt, ← sumPrimes_eq_logSum_eq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (zero_le_log_abs2 _)]

theorem mul_add_botEq_mul (hS : A.Struct70 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.fn119 (s * t) S + A.fn119 t (botEq (s * t) S) = A.fn119 s (aux23 t S) + A.fn119 t S := by
  rw [add_eq_logSum_eq d hS (struct_botEq _ hS), add_eq_logSum_eq d (struct_map_sub _ hS) hS]
  refine congrArg (fun f => (logSum f).toReal) (funext fun ℓ => ?_)
  rw [← relIncl_mul_add_rel, ← aux_botEq_mul_eq]
  rfl

theorem smul_eq_smul_eq (hS : A.Struct70 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.fn269 S (q • t) = d.fn269 S t + FinSystem.dimOf (aux23 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [DegreeFn.fn269, DegreeFn.fn269, smul_eq_add_dimOf_mul_log d hS hq, eq397 hq' (castMat_smul_eq_smul q t), botEq_eq_bot hq' (castMat_smul_eq_smul q t), add_assoc]

theorem eq_eq8 {t t' : Matrix κ ι ℤ} (h : S ≤ pullback (castMat ℚ t - castMat ℚ t') ⊥) : d.fn269 S t = d.fn269 S t' := by
  rw [DegreeFn.fn269, DegreeFn.fn269, eq455 fun ℓ => relIncl_eq_relIncl ℓ h, botEq, pullback_bot_eq_pullback h, aux23, map_eq_map2 h]

theorem eq_zero103 {t : Matrix κ ι ℤ} (h : aux23 t S = ⊥) : d.fn269 S t = 0 := by
  have h8 : botEq t S = S := inf_eq_left.2 (map_le_iff_le.1 h.le)
  have h9 : A.fn119 t S = 0 := eq_zero99 fun ℓ => (A.pl ℓ).T.rel2 (by
    rw [show S.map (castMat ℚ t) = ⊥ from h, inclOf_bot_eq_bot]
    exact bot_le)
  rw [DegreeFn.fn269, h8, h, h9, deg_bot_sub_eq_zero]
  ring

theorem eq441 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.fn269 S t = d.deg S - d.deg (aux23 t S) := by
  have h' : castMat ℚ s * castMat ℚ t = 1 := by rw [← castMat_mul_eq_castMat_mul_castMat2, h, castMat_one_matrix_eq_one2]
  rw [DegreeFn.fn269, eq_zero82 h, botEq, pullback_bot_sub_eq2 h', inf_bot_eq, deg_bot_sub_eq_zero, sub_zero, add_zero]

theorem aux_fromBlocks_zero_eq (hS : A.Struct70 S) (hS' : A.Struct70 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.fn269 (aux51 S S') (fromBlocks t 0 0 t') = d.fn269 S t + d.fn269 S' t' := by
  rw [DegreeFn.fn269, eq_add12 d (struct_aux2 hS hS') hS hS' fun ℓ => relIncl_fromBlocks_zero_aux ℓ t t' S S', botEq, aux23,
    castMat_fromBlocks_zero_eq_fromBlocks_castMat, oplus_pullback_fromBlocks_zero, oplus_map_fromBlocks_zero, d.oplus _ _ hS hS', d.oplus _ _ (struct_botEq t hS) (struct_botEq t' hS'),
    d.oplus _ _ (struct_map_sub _ hS) (struct_map_sub _ hS'), DegreeFn.fn269, DegreeFn.fn269]
  ring

theorem aux_submatrix_symm_eq2 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Struct70 S) (t : Matrix κ ι ℤ) :
    d.fn269 (aux21 e S) (t.submatrix f.symm e.symm) = d.fn269 S t := by
  have cast : castMat ℚ (t.submatrix f.symm e.symm) = (castMat ℚ t).submatrix f.symm e.symm := rfl
  rw [DegreeFn.fn269, eq455 fun ℓ => relIncl_submatrix_symm_aux ℓ e f t S, botEq, aux23, cast, aux_pullback_submatrix_symm, aux_map_submatrix_symm, d.reindex e _ hS,
    d.reindex e _ (struct_botEq t hS), d.reindex f _ (struct_map_sub _ hS), DegreeFn.fn269]

theorem app_eq10 (g : RenamingGroup CoordIdx) (hS : A.Struct70 S) (t : Matrix κ ι ℤ) :
    d.fn269 ((A.act.hom g).app ι S) t = d.fn269 S t := by
  have h8 : botEq t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (botEq t S) := by
    rw [LatticeSystem.Hom.app_eq_app, (A.act.hom g).fintypeMatrix3, LatticeSystem.Hom.appBotEqBot]
  rw [DegreeFn.fn269, eq455 fun ℓ => relIncl_app_eq_relIncl ℓ g t S, h8, aux23, ← (A.act.hom g).fintypeMatrix2, d.act g _ hS,
    d.act g _ (struct_botEq t hS), d.act g _ (struct_map_sub _ hS), DegreeFn.fn269]

theorem mul_eq_add_log [DecidableEq κ] (hS : A.Struct70 S) {t : Matrix κ ι ℤ} (ht : aux23 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.fn269 S (p * t) = d.fn269 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (castMat ℚ p).det := by
    rw [castMat, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have h10 : aux23 (p * t) S = aux23 t S := by
    rw [aux_mul_eq_aux2, ht]
    exact LatticeSystem.Sub.top_sub_map_eq (Matrix.mul_nonsing_inv _ hu)
  have h8 : botEq (p * t) S = botEq t S := by
    rw [botEq, castMat_mul_eq_castMat_mul_castMat2, ← pullback_eq_pullback_mul, pullback_bot_sub_eq2 (Matrix.nonsing_inv_mul _ hu)]
  rw [DegreeFn.fn269, h10, h8, mul_eq_add_log_abs_det_abs d hS ht hp, DegreeFn.fn269, add_assoc]

theorem mul_add_botEq_mul_eq_add_aux (hS : A.Struct70 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.fn269 S (s * t) + d.fn269 (botEq (s * t) S) t = d.fn269 S t + d.fn269 (aux23 t S) s := by
  have := mul_add_botEq_mul d hS s t
  simp only [DegreeFn.fn269, botEq_mul_eq_botEq, aux_botEq_mul_eq, aux_mul_eq_aux2]
  linarith

theorem aux_fromCols_eq_sub [DecidableEq ι'] (hS : A.Struct70 S) (hS' : A.Struct70 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : aux23 t' S' ≤ aux23 t S) :
    d.fn269 (aux51 S S') (fromCols t t') = d.fn269 S t -
      d.fn269 (botEq (fromCols t t') (aux51 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := struct_aux2 hS hS'
  have h9 := eq_add12 d hS hX (struct_botEq _ hX) fun ℓ => relIncl_eq_relIncl_fromCols_aux_add_relIncl ℓ h
  have h10 : aux23 (fromCols t t') (aux51 S S') = aux23 t S := by
    rw [aux23, castMat_fromCols_eq_fromCols, oplus_map_fromCols_eq, sup_eq_left.2 h]
  have h6 : aux23 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (botEq (fromCols t t') (aux51 S S')) = S' := by
    rw [aux23, botEq, castMat_fromCols_eq_fromCols, castMat_fromCols_eq_fromCols, castMat_zero_matrix_eq, castMat_one_matrix_eq_one2, oplus_pullback_fromCols_bot]
    exact inf_eq_left.2 (map_le_iff_le.1 h)
  have h8 : botEq (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (botEq (fromCols t t') (aux51 S S')) =
      aux51 (botEq t S) ⊥ := by
    rw [botEq, botEq, castMat_fromCols_eq_fromCols, castMat_fromCols_eq_fromCols, castMat_zero_matrix_eq, castMat_one_matrix_eq_one2, oplus_pullback_fromCols_bot_pullback_fromCols]
  simp only [DegreeFn.fn269, h10, h6, h8]
  rw [d.oplus _ _ hS hS', d.oplus _ _ (struct_botEq t hS) struct_bot_sub2, deg_bot_sub_eq_zero]
  linarith

end CardMulCard
end CoreLib
