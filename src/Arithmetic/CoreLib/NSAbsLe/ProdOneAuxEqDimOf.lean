module

public import Arithmetic.CoreLib.NSAbsLe.StructPullbackBot

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSAbsLe
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} (d : DegreeFn A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev eq_gt {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev fn264 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem aux_pullback_bot_map [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ LatticeSystem.Sub.pullback (t' - t * g) ⊥) :
    (aux51 (S ⊓ LatticeSystem.Sub.pullback t ⊥) S').map (eq_gt (-g)) = aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, actOn A.M.W t' b = actOn A.M.W t (actOn A.M.W g b) := fun b hb => by
    have := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 (h₂ hb))
    rwa [actOn_sub_eq_actOn_sub_actOn, actOn_mul_eq_actOn2, sub_eq_zero] at this
  refine eq213 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_fromBlocks_eq_elim_actOn_eq, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, actOn_zero_eq_zero,
    actOn_sub_eq_sub_actOn, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change actOn A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + actOn A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change actOn A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem prodOne_le_prodOne_add (hS : A.Struct70 S) (hS' : A.Struct70 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : AbsLeDef g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ LatticeSystem.Sub.pullback (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.prodOneSubDimOf S' t' ≤ d.prodOneSubDimOf S t + 2 * mulLogMul (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := struct_aux2 (struct_pullback_bot hS t) hS'
  have plus := d.prodOne_aux_fromCols_eq hS hS' t t' h₃.le
  have x2 := prodOne_aux_fromCols_eq_prodOne_sub_prodOne d hS hS' t t' h₃.ge
  have cut := prodOne_fromCols_one_matrix_zero_matrix_le d (struct_pullback_bot (struct_aux2 hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * eq_gt (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := prodOne_mul_eq_prodOne_add_prodOne_map d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := eq_gt (-g)) fun x hx => by
    have h₀ := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx.2)
    rw [snd, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, zero_add] at h₀
    rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_one_matrix_eq2, actOn_fromBlocks_eq_elim_actOn_eq, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have aux23 := prodOne_le_mulLog_card d hK (g := eq_gt (-g)) (s := eq_gt g)
    (by simp [fromBlocks_multiply])
    (absLe_fromBlocks absLe_one_matrix_one (fun k i => by simpa using hg k i) absLe_zero_matrix_one absLe_one_matrix_one)
  rw [snd, prodOne_aux_fromCols_zero d (struct_pullback_bot hS t) hS', aux_pullback_bot_map h₁ h₂] at mul
  rw [Fintype.card_sum] at aux23
  linarith

theorem aux18 (hS : A.Struct70 S) (hS' : A.Struct70 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : AbsLeDef g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ LatticeSystem.Sub.pullback (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.prodOneSubDimOf S' t' ≤ d.prodOneSubDimOf S t + FinSystem.dimOf (M := A.M) (S.map t) * Real.log N +
      3 * mulLogMul (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, x2, hgx⟩ := zero_lt_and_le_and_absLe hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := prodOne_le_prodOne_add d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (absLe2 (absLe_smul_abs_mul hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((map_smul_le_map _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [map_smul_eq_map2 hx.ne'.isUnit, h₃])
  rw [d.prodOne_smul_eq_prodOne hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' x2) (FinSystem.zero_le_dimOf (M := A.M) (S.map t))
  have := zero_le_mulLog (Fintype.card ι + Fintype.card ι')
  linarith

theorem fn103 (hS : A.Struct70 S) (hS' : A.Struct70 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.prodOneSubDimOf S t₁ + d.prodOneSubDimOf S' t₂ - mulLogMul (Fintype.card ι + Fintype.card ι') ≤
      d.prodOneSubDimOf (aux51 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := struct_pullback_bot hS' t₂
  have field49 : (aux51 S S').map (fromBlocks t₁ t₃ 0 t₂) = aux51 ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨mem_top_sub_one _, mem_top_sub_one _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ mem_top_sub_one _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - actOn A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ mem_top_sub_one _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, elim_eq_gt_inl_eq_gt_inr]
  have h6 : aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = aux51 S (S' ⊓ LatticeSystem.Sub.pullback t₂ ⊥) :=
    eq213 fun x => by
      simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_oplus_one_iff_eq_gt_inl, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add, and_assoc]
  have top : d.prodOneSubDimOf (aux51 S (S' ⊓ LatticeSystem.Sub.pullback t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.prodOneSubDimOf (aux51 S (S' ⊓ LatticeSystem.Sub.pullback t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← prodOne_fromRows_zero_matrix d (κ' := κ') (struct_aux2 hS hK) (fromCols t₁ t₃)]
    refine d.prodOne_eq_prodOne2 (struct_aux2 hS hK) fun x hx => ?_
    rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_fromBlocks_eq_elim_actOn_eq, actOn_fromRows_eq_elim, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_zero_eq_zero,
      mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 (mem_oplus_one_iff_eq_gt_inl.1 hx).2.2), add_zero, sub_self]
  have mul := d.prodOne_mul_add_prodOne (struct_aux2 hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.prodOne_aux_fromCols_eq hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := prodOne_fromCols_zero_matrix d (struct_pullback_bot (struct_aux2 hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [h6, top, field49, prodOne_aux_fromCols_zero d struct_top_sub struct_top_sub, prodOne_aux_fromCols_zero_matrix_eq_prodOne d hS hS'] at mul
  linarith

theorem aux_pullback_fromCols_smul [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t (x • t')) ⊥).map (fn264 ι ι' x) =
      aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * fn264 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← pullback_eq_pullback_mul, pullback_map_eq_map, oplus_map_fromBlocks_zero, map_smul_eq_map2 hx.isUnit, LatticeSystem.Sub.map_one_matrix_eq,
    LatticeSystem.Sub.map_one_matrix_eq]

theorem fn64 (hS : A.Struct70 S) (hS' : A.Struct70 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.prodOneSubDimOf (aux51 S S') (fromCols t (x • t')) ≤ d.prodOneSubDimOf (aux51 S S') (fromCols t t') +
      FinSystem.dimOf S' * Real.log |(x : ℝ)| + mulLogMul (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := struct_pullback_bot (struct_aux2 hS hS') (fromCols t t')
  have plus := d.prodOne_aux_fromCols_eq hS hS' t t' h
  have x2 := d.prodOne_aux_fromCols_eq hS hS' t (x • t') ((map_smul_le_map _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * fn264 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := prodOne_mul_eq_prodOne_add_prodOne_map d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := fn264 ι ι' x⁻¹) fun y hy => by
    have h₀ := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hy.2)
    rw [snd, smul_eq_smul40, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_one_matrix_eq2, actOn_fromBlocks_eq_elim_actOn_eq, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := aux_pullback_fromCols_smul (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have aux23 := prodOne_le_mulLog_card d hK (g := fn264 ι ι' x⁻¹) (s := fn264 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (absLe_fromBlocks absLe_one_matrix_one absLe_zero_matrix_one absLe_zero_matrix_one (absLe2 (absLe_smul_abs_mul absLe_one_matrix_one _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have dimOfLe : FinSystem.dimOf (M := A.M) ((aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ FinSystem.dimOf S' := FinSystem.dimOf_le_dimOf2 <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right dimOfLe (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.prodOne_smul_eq_prodOne hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at aux23
  linarith

theorem prodOne_aux_eq_dimOf [DecidableEq ι] [DecidableEq ι'] (hS : A.Struct70 S) (hS' : A.Struct70 S') {x : ℚ} (hx : x ≠ 0) :
    d.prodOneSubDimOf (aux51 S S') (fn264 ι ι' x) =
      FinSystem.dimOf S' * Real.log |(x : ℝ)| := by
  rw [d.prodOne_aux_fromBlocks_zero hS hS', d.prodOne_smul_eq_prodOne hS' _ hx, d.prodOne_one_matrix_eq hS, d.prodOne_one_matrix_eq hS', LatticeSystem.Sub.map_one_matrix_eq, zero_add, zero_add]

theorem prodOne_aux_fromCols_smul_add_prodOne_aux [DecidableEq ι] (hS : A.Struct70 S) (hS' : A.Struct70 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.prodOneSubDimOf (aux51 S S') (fromCols t (x • t')) +
        d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.prodOneSubDimOf (aux51 S S') (fromCols t t') +
        d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FinSystem.dimOf (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have mulAddTheoremComm := d.prodOne_mul_add_prodOne (struct_aux2 hS hS') (fromCols t t') (fn264 ι ι' x)
  have mulAddOneDivSub := d.prodOne_mul_add_prodOne (struct_pullback_bot (struct_aux2 hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (fn264 ι ι' x)
  have h6 : (aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t (x • t')) ⊥) ⊓
      LatticeSystem.Sub.pullback (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = aux51 ⊥ (S' ⊓ LatticeSystem.Sub.pullback t' ⊥) :=
    eq213 fun y => by
      simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, add_zero, smul_eq_smul40]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at mulAddTheoremComm mulAddOneDivSub
  rw [oplus_map_fromBlocks_zero, map_smul_eq_map2 hx.isUnit, LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.map_one_matrix_eq, prodOne_aux_eq_dimOf d hS hS' hx] at mulAddTheoremComm
  rw [h6, aux_pullback_fromCols_smul t t' hx, prodOne_aux_eq_dimOf d struct_bot_sub2 (struct_pullback_bot hS' t') hx] at mulAddOneDivSub
  rw [FinSystem.dimOf_eq_dimOf_map t' S'] at mulAddTheoremComm
  linarith

end NSAbsLe
end CoreLib
