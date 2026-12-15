module

public import Arithmetic.CoreLib.NSAbsLe.ProdOneAuxEqDimOf
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRelAdd

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace CoreLib
namespace NSAbsLe
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} (d : DegreeFn A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem struct_pullback (h₀ : A.Struct70 S₀) (hU : A.Struct70 U) : A.Struct70 (S₀ ⊓ U.pullback t) := struct43 h₀ (struct_pullback_sub t hU)

theorem pullback_map_eq3 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.pullback t).map t = U := by
  rw [pullback_map_eq_map, ht, top_inf_eq]

theorem abs_prodOne_sub_prodOne_sub_prodOne_aux (h₀ : A.Struct70 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Struct70 U) {q : ℚ} (hq : 0 < q)
    (hn : AbsLeDef t q) : |d.prodOnePullbackDef S₀ t U - (d.prodOneSubDimOf S₀ t - d.prodOneSubDimOf (aux51 S₀ U) (fromCols t (q • 1)) +
      FinSystem.dimOf U * Real.log q)| ≤ 3 * mulLogMul (2 * Fintype.card ι + 1) := by
  classical
  set K := aux51 S₀ U ⊓ LatticeSystem.Sub.pullback (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with h6
  have hK : A.Struct70 K := struct_pullback_bot (struct_aux2 h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have h8 : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      actOn A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [h6, mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, smul_eq_smul40, actOn_one_matrix_eq2, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.pullback t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := h8.1 hx
    rw [actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, actOn_zero_eq_zero, add_zero]
    exact ⟨ha, mem_pullback_one_iff_actOn_mem_one.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.pullback t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [actOn_fromRows_eq_elim, actOn_one_matrix_eq2, smul_eq_smul40]
    refine h8.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (actOn A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.pullback t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← LatticeSystem.Sub.map_eq_map_mul]; exact map_le_map2 t fst
    · exact (congrArg (LatticeSystem.Sub.map · _) e₂).trans_le ((LatticeSystem.Sub.map_eq_map_mul _ _ _).symm.trans_le (map_le_map2 _ graph))
  have up := aux18 d (struct_pullback h₀ hU) hK one_pos
    (show AbsLeDef (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [absLe_one_matrix_one k i, absLe_zero_matrix_one k i])
    fst (by rw [← e₁, sub_self, pullback_zero_matrix_eq]; exact le_top) image
  have down := aux18 d hK (struct_pullback h₀ hU) one_pos
    (show AbsLeDef (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact absLe_one_matrix_one k i
      · refine absLe2 (absLe_smul_abs_mul hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, pullback_zero_matrix_eq]; exact le_top) image.symm
  have agree : K ≤ LatticeSystem.Sub.pullback (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, smul_eq_smul40, actOn_fromCols_eq_actOn, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_zero_eq_zero, actOn_one_matrix_eq2, add_zero,
      zero_add, (h8.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← map_smul_eq_map2 (neg_ne_zero.2 hq.ne').isUnit, ← pullback_map_eq3 ht U, ← image]
    refine eq213 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 (agree hx))
    rw [actOn_sub_eq_actOn_sub_actOn, sub_eq_zero] at this
    rw [this]
  have scale := d.prodOne_eq_prodOne2 hK agree
  have plus := d.prodOne_aux_fromCols_eq h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.prodOne_smul_eq_prodOne hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [DegreeFn.prodOnePullbackDef, abs_le, plus]
  constructor <;> linarith

theorem prodOne_le_prodOne_map_add_dimOf_eq (h₀ : A.Struct70 S₀) (hS' : A.Struct70 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : AbsLeDef g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ LatticeSystem.Sub.pullback (t' - q • (t * g)) ⊥) :
    d.prodOneSubDimOf S' t' ≤ d.prodOnePullbackDef S₀ t (S'.map t') + FinSystem.dimOf (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * mulLogMul (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [LatticeSystem.Sub.map_eq_map_mul, ← map_smul_eq_map2 hq.isUnit]
    refine eq213 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 (h₂ hx))
    rw [actOn_sub_eq_actOn_sub_actOn, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').pullback t := le_inf h₁ (map_le_iff_le.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').pullback t).map t = S'.map t' :=
    le_antisymm (map_le_iff_le.2 inf_le_right) (image.ge.trans (map_le_map2 t le))
  have hX := struct_pullback (t := t) h₀ (struct_map_sub t' hS')
  have := aux18 d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [map_smul_eq_map2 hq.isUnit, image'])
  rwa [d.prodOne_smul_eq_prodOne hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem relIncl_fromCols_one_matrix_one_aux_eq [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.relInclOfMap ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (aux51 X X') =
      (A.pl ℓ).T.rel (A.inclOf ℓ (X ⊔ X')) (A.inclOf ℓ X ⊔ A.inclOf ℓ X') := by
  have cast : castMat ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [relInclOfMap, cast, A.fintypeSub2, oplus_map_fromCols_eq, oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.map_one_matrix_eq,
    LatticeSystem.Sub.map_one_matrix_eq]

theorem relIncl_add_relIncl_add [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : aux23 s (X ⊓ X') = aux23 s X ⊓ aux23 s X') :
    A.relInclOfMap ℓ s X + A.relInclOfMap ℓ s X' + A.relInclOfMap ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (aux51 (aux23 s X) (aux23 s X')) ≤
      A.relInclOfMap ℓ s (X ⊔ X') + A.relInclOfMap ℓ s (X ⊓ X') + A.relInclOfMap ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (aux51 X X') := by
  set T := (A.pl ℓ).T.toLatticeSystemRelFintypeSubImp
  have modular := T.rel_add_rel_eq_rel_add_rel (A.field76 ℓ s X) (A.field76 ℓ s X')
  have meet : T.rel (A.inclOf ℓ (aux23 s X) ⊓ A.inclOf ℓ (aux23 s X')) ((A.inclOf ℓ X).map s ⊓ (A.inclOf ℓ X').map s) ≤
      A.relInclOfMap ℓ s (X ⊓ X') := by
    rw [← inclOf_eq_inclOf3, ← h, relInclOfMap, inclOf_eq_inclOf3 ℓ X X']
    exact T.rel_le_rel3 _ (map_le_map _ _ _)
  have join : T.rel (A.inclOf ℓ (aux23 s X ⊔ aux23 s X')) (A.inclOf ℓ (aux23 s X) ⊔ A.inclOf ℓ (aux23 s X')) +
      T.rel (A.inclOf ℓ (aux23 s X) ⊔ A.inclOf ℓ (aux23 s X')) ((A.inclOf ℓ X).map s ⊔ (A.inclOf ℓ X').map s) ≤
      A.relInclOfMap ℓ s (X ⊔ X') + T.rel (A.inclOf ℓ (X ⊔ X')) (A.inclOf ℓ X ⊔ A.inclOf ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.field76 ℓ s X) (A.field76 ℓ s X'))
      (sup_le ((A.inclOf ℓ).mono le_sup_left) ((A.inclOf ℓ).mono le_sup_right)), ← LatticeSystem.Sub.map3, ← LatticeSystem.Sub.map3]
    exact (T.rel_le_rel_add_rel _ ((A.inclOf ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.rel_le_rel6 _ _ _) _)
  rw [relIncl_fromCols_one_matrix_one_aux_eq, relIncl_fromCols_one_matrix_one_aux_eq, show A.relInclOfMap ℓ s X + A.relInclOfMap ℓ s X' = _ from modular, add_right_comm,
    add_right_comm (A.relInclOfMap _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem add_sum_primes_log [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.Struct70 X)
    (hX' : A.Struct70 X') (h : aux23 s (X ⊓ X') = aux23 s X ⊓ aux23 s X') :
    A.fn119 s X + A.fn119 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ (aux23 s X) (aux23 s X') ≤
      A.fn119 s (X ⊔ X') + A.fn119 s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ X X' := by
  have sum : A.sumPrimesOfReal s X + A.sumPrimesOfReal s X' + A.sumPrimesOfReal (fromCols (1 : Matrix κ κ ℤ) 1) (aux51 (aux23 s X) (aux23 s X')) ≤
      A.sumPrimesOfReal s (X ⊔ X') + A.sumPrimesOfReal s (X ⊓ X') + A.sumPrimesOfReal (fromCols (1 : Matrix ι ι ℤ) 1) (aux51 X X') := by
    simp only [sumPrimesOfReal, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (relIncl_add_relIncl_add ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (struct_aux2 (struct_map_sub (castMat ℚ s) hX) (struct_map_sub (castMat ℚ s) hX'))
  have f₄ := d.summable s _ (struct42 hX hX')
  have f₅ := d.summable s _ (struct43 hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (struct_aux2 hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← eq369 f₁, ← eq369 f₂, ← eq369 f₃, ← eq369 f₄, ← eq369 f₅, ← eq369 f₆] at this
  simpa only [relIncl_eq_relIncl_fromCols, fn119] using this

theorem aux_prodOne_eq_map (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : aux23 (prodOneMulNum t) X = X.map t := by
  rw [aux23, castMat_prodOne_eq_prodOne_smul, map_smul_eq_map2 (IsUnit.mk0 _ (by exact_mod_cast (zero_lt_prodOne t).ne'))]

theorem prodOne_add_deg_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.prodOnePullbackDef S₀ t U + d.deg U = d.deg (S₀ ⊓ U.pullback t) - d.deg (S₀ ⊓ LatticeSystem.Sub.pullback t ⊥) +
      A.fn119 (prodOneMulNum t) (S₀ ⊓ U.pullback t) - FinSystem.dimOf U * Real.log (prodOneDen t) := by
  have h6 : botEq (prodOneMulNum t) (S₀ ⊓ U.pullback t) = S₀ ⊓ LatticeSystem.Sub.pullback t ⊥ := by
    rw [botEq, castMat_prodOne_eq_prodOne_smul, pullback_smul_eq_pullback (IsUnit.mk0 _ (by exact_mod_cast (zero_lt_prodOne t).ne')), inf_assoc,
      ← LatticeSystem.Sub.pullback_eq_pullback, inf_bot_eq]
  rw [DegreeFn.prodOnePullbackDef, DegreeFn.prodOneSubDimOf, DegreeFn.fn269, h6, aux_prodOne_eq_map, pullback_map_eq3 ht]
  ring

theorem prodOne_add_deg_add_prodOne_add_deg (h₀ : A.Struct70 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Struct70 U) (hU' : A.Struct70 U') :
    (d.prodOnePullbackDef S₀ t U + d.deg U) + (d.prodOnePullbackDef S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ U U' -
      4 * Fintype.card ι ≤ (d.prodOnePullbackDef S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.prodOnePullbackDef S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').pullback t = (S₀ ⊓ U.pullback t) ⊓ (S₀ ⊓ U'.pullback t) := by
    rw [LatticeSystem.Sub.pullback_eq_pullback, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').pullback t = (S₀ ⊓ U.pullback t) ⊔ (S₀ ⊓ U'.pullback t) := by
    have hle : (S₀ ⊓ U.pullback t) ⊔ (S₀ ⊓ U'.pullback t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : LatticeSystem.Sub.pullback t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.pullback t) ⊔ (S₀ ⊓ U'.pullback t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (aux293 t bot_le)))
    conv_lhs => rw [← pullback_map_eq3 ht U, ← pullback_map_eq3 ht U', ← LatticeSystem.Sub.map3, LatticeSystem.Sub.map_pullback_eq2, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have modular := add_sum_primes_log d (prodOneMulNum t) (struct_pullback (t := t) h₀ hU) (struct_pullback (t := t) h₀ hU')
    (by rw [← meet, aux_prodOne_eq_map, aux_prodOne_eq_map, aux_prodOne_eq_map, pullback_map_eq3 ht, pullback_map_eq3 ht, pullback_map_eq3 ht])
  have sup := d.aux214 (struct_pullback (t := t) h₀ hU) (struct_pullback (t := t) h₀ hU')
  have dimOf := congrArg (· * Real.log (prodOneDen t)) (FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf U U')
  rw [aux_prodOne_eq_map, aux_prodOne_eq_map, pullback_map_eq3 ht, pullback_map_eq3 ht] at modular
  simp only [prodOne_add_deg_eq d ht, meet, join]
  linarith

end NSAbsLe
end CoreLib
