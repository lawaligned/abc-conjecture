module

public import Arithmetic.CoreLib.DegreeFn.MonotoneMulLog
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSAbsLe
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_aux_one_iff_mem {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (aux21 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have h9 : ∀ z : ι → A.M.W, actOn A.M.W (eqOneZero ℚ e) z = fun k => z (e.symm k) := fun z =>
    actOn_eq_gt e.symm _ (fun k => by simp [eqOneZero]) (fun k i h => by simp [eqOneZero, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [h9] using hz
  · exact fun h => ⟨_, h, by simp [h9]⟩

theorem mem_boxProd_one_iff_eq_gt_mem {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (ProjLine.boxProd U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [ProjLine.boxProd, ← Finset.inf_univ_eq_iInf]
  refine mem_inf_one_iff.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (mem_pullback_one_iff_actOn_mem_one.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (actOn_eq_gt (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem elim_eq_gt_inl_eq_gt_inr {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := aux21 (Equiv.sumComm ι ι') X

theorem swap_aux_eq_aux (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (aux51 S S') = aux51 S' S :=
  eq213 fun _ => by rw [mem_aux_one_iff_mem]; exact and_comm

theorem swap_aux_pullback_fromCols (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t t') ⊥) = aux51 S' S ⊓ LatticeSystem.Sub.pullback (fromCols t' t) ⊥ :=
  eq213 fun _ => by
    simp only [mem_aux_one_iff_mem, mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, actOn_fromCols_eq_actOn, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem struct_pullback_bot {S : A.M.Sub ι} (hS : A.Struct70 S) (t : Matrix κ ι ℚ) : A.Struct70 (S ⊓ LatticeSystem.Sub.pullback t ⊥) :=
  struct43 hS (struct_pullback_sub t struct_bot_sub2)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem absLe_fromBlocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : AbsLeDef a N) (hb : AbsLeDef b N) (hc : AbsLeDef c N) (he : AbsLeDef e N) : AbsLeDef (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem absLe_zero_matrix_one : AbsLeDef (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem absLe_one_matrix_one [DecidableEq ι] : AbsLeDef (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem absLe_smul_abs_mul {g : Matrix κ ι ℚ} {N : ℝ} (hg : AbsLeDef g N) (x : ℚ) : AbsLeDef (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem absLe2 {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : AbsLeDef g N) (h : N ≤ N') : AbsLeDef g N' :=
  fun k i => (hg k i).trans h

theorem zero_lt_and_le_and_absLe {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : AbsLeDef g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ AbsLeDef g x := by
  obtain ⟨q, hq₀, h9⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact h9.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem mul_log_le_mulLog2 (m : ℕ) : m * Real.log 2 ≤ mulLogMul m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mulLogMul]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem sumLog_le_card (g : Matrix ι ι ℤ) : sumLogOne g ≤ mulLogMul (Fintype.card ι) := by
  classical
  rw [sumLogOne, mulLogMul, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_supEq_prodOne_le {g : Matrix κ ι ℚ} (hg : AbsLeDef g 1) :
    Real.log (supEqGtOneNatAbs (prodOneMulNum g)) ≤ Real.log (prodOneDen g) := by
  have hd := zero_lt_prodOne g
  have le : supEqGtOneNatAbs (prodOneMulNum g) ≤ prodOneDen g := Finset.sup_le fun p _ => by
    have e : ((prodOneMulNum g p.1 p.2 : ℤ) : ℚ) = prodOneDen g * g p.1 p.2 := congrFun (congrFun (castMat_prodOne_eq_prodOne_smul g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((prodOneMulNum g p.1 p.2 : ℤ) : ℚ)| ≤ prodOneDen g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (supEqGtOneNatAbs (prodOneMulNum g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : DegreeFn A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem prodOne_le_mulLog_card [DecidableEq ι] (hS : A.Struct70 S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : AbsLeDef g 1) :
    d.prodOneSubDimOf S g ≤ mulLogMul (Fintype.card ι) := by
  have hd : (prodOneDen g : ℚ) ≠ 0 := by exact_mod_cast (zero_lt_prodOne g).ne'
  have hs' : ((prodOneDen g : ℚ)⁻¹ • s) * castMat ℚ (prodOneMulNum g) = 1 := by
    rw [castMat_prodOne_eq_prodOne_smul, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (prodOneMulNum g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (castMat ℚ (prodOneMulNum g)).mulVec (fun i => (z i : ℚ)) = fun k => ((prodOneMulNum g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((prodOneDen g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have h6 : botEq (prodOneMulNum g) S = ⊥ := by rw [botEq, pullback_bot_sub_eq2 hs', inf_bot_eq]
  have hlg : FinSystem.dimOf (M := A.M) (S.map g) = FinSystem.dimOf S := by
    rw [FinSystem.dimOf_eq_dimOf_map g S, pullback_bot_sub_eq2 hs, inf_bot_eq, FinSystem.dimOf_bot_sub_eq, add_zero]
  have := d.aux23 (prodOneMulNum g) S hS inj
  have := sumLog_le_card (prodOneMulNum g)
  have := mul_le_mul_of_nonneg_left (log_supEq_prodOne_le hg) (FinSystem.zero_le_dimOf S)
  rw [DegreeFn.prodOneSubDimOf, DegreeFn.fn269, h6, d.deg_bot_sub_eq_zero, hlg]
  linarith

theorem prodOne_fromCols_one_matrix_zero_matrix_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Struct70 X) :
    d.prodOneSubDimOf X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ mulLogMul (Fintype.card ι + Fintype.card ι') := by
  have cast : castMat ℚ (eqInlOne ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [eqInlOne, one_apply, eq_comm]
  have h9 : ∀ x : ι' → A.M.W, actOn A.M.W (castMat ℚ (eqInrOne ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [actOn_eq_sum_smul, eqInrOne]
  have h6 : botEq (eqInlOne ι ι') X = aux51 ⊥ (flat X) := eq213 fun x => by
    simp only [botEq, cast, mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, actOn_zero_eq_zero, add_zero, h9]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, elim_eq_gt_inl_eq_gt_inr]
  have := d.cut X hX
  have := mul_log_le_mulLog2 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.prodOne_castMat_eq hX, DegreeFn.fn269, h6, d.oplus _ _ struct_bot_sub2 (struct_pullback_sub _ hX), d.deg_bot_sub_eq_zero,
    ← Fintype.card_sum]
  linarith

theorem prodOne_swap_fromCols_eq {X : A.M.Sub (ι ⊕ ι')} (hX : A.Struct70 X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.prodOneSubDimOf (swap X) (fromCols t' t) = d.prodOneSubDimOf X (fromCols t t') := by
  rw [← d.prodOne_aux_submatrix_symm (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem prodOne_fromCols_zero_matrix [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Struct70 X) :
    d.prodOneSubDimOf X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ mulLogMul (Fintype.card ι + Fintype.card ι') := by
  rw [← prodOne_swap_fromCols_eq d hX, add_comm]
  exact prodOne_fromCols_one_matrix_zero_matrix_le d (struct_map_sub _ hX)

theorem prodOne_aux_fromCols_eq_prodOne_sub_prodOne [DecidableEq ι] (hS : A.Struct70 S) (hS' : A.Struct70 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.prodOneSubDimOf (aux51 S S') (fromCols t t') = d.prodOneSubDimOf S' t' -
      d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← prodOne_swap_fromCols_eq d (struct_aux2 hS hS'), swap_aux_eq_aux, d.prodOne_aux_fromCols_eq hS' hS t' t h, ← swap_aux_pullback_fromCols,
    prodOne_swap_fromCols_eq d (struct_pullback_bot (struct_aux2 hS hS') _)]

theorem prodOne_aux_fromCols_zero [DecidableEq ι'] (hS : A.Struct70 S) (hS' : A.Struct70 S') :
    d.prodOneSubDimOf (aux51 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.Struct70 X → d.prodOneSubDimOf X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.prodOne_eq_zero hX (le_bot_iff.1 (map_le_iff_le.2 (by rw [pullback_zero_matrix_eq]; exact le_top)))
  have := d.prodOne_aux_fromCols_eq hS hS' (0 : Matrix Unit ι ℚ) 0
    ((map_le_iff_le.2 (by rw [pullback_zero_matrix_eq]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (struct_aux2 hS hS'), zero hS, pullback_zero_matrix_eq, inf_top_eq] at this
  linarith

theorem prodOne_aux_fromCols_one [DecidableEq ι] (hS : A.Struct70 S) (hS' : A.Struct70 S') :
    d.prodOneSubDimOf (aux51 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← prodOne_swap_fromCols_eq d (struct_aux2 hS hS'), swap_aux_eq_aux, prodOne_aux_fromCols_zero d hS' hS]

theorem prodOne_mul_eq_prodOne_add_prodOne_map [DecidableEq ι] (hS : A.Struct70 S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ LatticeSystem.Sub.pullback (p * g) ⊥ ≤ LatticeSystem.Sub.pullback (g - 1) ⊥) :
    d.prodOneSubDimOf S (p * g) = d.prodOneSubDimOf S g + d.prodOneSubDimOf (S.map g : A.M.Sub ι) p := by
  have hK := struct_pullback_bot hS (p * g)
  rw [← d.prodOne_mul_add_prodOne hS p g, d.prodOne_eq_prodOne2 hK h, d.prodOne_one_matrix_eq hK, add_zero]

theorem prodOne_aux_fromCols_zero_matrix_eq_prodOne (hS : A.Struct70 S) (hS' : A.Struct70 S') (t' : Matrix κ ι' ℚ) :
    d.prodOneSubDimOf (aux51 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.prodOneSubDimOf S' t' := by
  classical
  have := d.prodOne_mul_add_prodOne (struct_aux2 hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have h6 : aux51 S S' ⊓ LatticeSystem.Sub.pullback (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = aux51 S (S' ⊓ LatticeSystem.Sub.pullback t' ⊥) :=
    eq213 fun x => by
      simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_oplus_one_iff_eq_gt_inl, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add, and_assoc]
  have h8 : (aux51 S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq, sup_eq_right]
    exact map_le_iff_le.2 (by rw [pullback_zero_matrix_eq]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, h6, h8, prodOne_aux_fromCols_zero d hS hS',
    prodOne_aux_fromCols_zero d hS (struct_pullback_bot hS' _), add_zero, zero_add] at this

theorem prodOne_fromRows_zero_matrix (hS : A.Struct70 S) (t : Matrix κ ι ℚ) :
    d.prodOneSubDimOf S (fromRows t (0 : Matrix κ' ι ℚ)) = d.prodOneSubDimOf S t := by
  classical
  have := d.prodOne_mul_add_prodOne hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have h8 : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = aux51 (S.map t) ⊥ := eq213 fun y => by
    simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_fromRows_eq_elim, actOn_zero_eq_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', elim_eq_gt_inl_eq_gt_inr]⟩
  have h9 : d.prodOneSubDimOf (S ⊓ LatticeSystem.Sub.pullback t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.prodOne_eq_zero (struct_pullback_bot hS t) <| le_bot_iff.1 <| map_le_iff_le.2 fun x hx => by
      rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromRows_eq_elim, actOn_zero_eq_zero, mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, h9, h8,
    prodOne_aux_fromCols_one d (struct_map_sub t hS) struct_bot_sub2] at this
  linarith

end NSAbsLe
end CoreLib
