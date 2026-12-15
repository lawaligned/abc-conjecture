module

public import Arithmetic.CoreLib.NSActOnCast.SumPrimesEqZeroAnd

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSActOnCast
open GlobalSystem
variable {A : GlobalSystem} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem aux114 {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem mul_dimOf (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.AbsNilFintype ι S (fun _ => α) 0 X (α * FinSystem.dimOf S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [eq_bot3 S, FinSystem.dimOf_bot_sub_eq, mul_zero]
    exact AbsNilFintype.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := aux114 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (aux23 (symmElimSub e 0) S)
    have h6 := AbsNilFintype.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.sumPrimesOfReal (symmElimSub e 0) S + X, ?_⟩
    convert h6 using 1
    simp
    ring

def fn27 (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def fromColsOneMatrix {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def eqElimInl {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem fromCols_submatrix_eq_gt (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    fromColsOneMatrix (g.submatrix id fun i => e (some i)) *
      symmElimSub (eqElimInl e κ) (Sum.elim 0 fun k => -g k (e none)) = fromColsOneMatrix g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, fromColsOneMatrix, symmElimSub, eqElimInl, Matrix.one_apply]
  · simp [Matrix.mul_apply, fromColsOneMatrix, symmElimSub, eqElimInl, Matrix.one_apply]

omit [Fintype κ] in
theorem eq_none_eq_zero (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    fn27 g k = (if g k (e none) = 0 then 0 else 1) + fn27 (g.submatrix id fun i => e (some i)) k := by
  rw [fn27, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem add_sumPrimes_fromCols_le {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      FinSystem.dimOf (aux23 (fromColsOneMatrix g) S) = FinSystem.dimOf S →
      A.AbsNilFintype κ (aux23 (fromColsOneMatrix g) S) b (fun k => c k + fn27 g k) X y →
      ∃ X', X + A.sumPrimesOfReal (fromColsOneMatrix g) S ≤ X' ∧ A.AbsNilFintype (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : fromColsOneMatrix g = eqOneZero ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [fromColsOneMatrix, eqOneZero, hk, eq_comm]
    obtain ⟨h0, x2⟩ := sumPrimes_eq_zero_and (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert x2 using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [fn27]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := aux114 hι
    set p := symmElimSub (eqElimInl e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : fromColsOneMatrix g' * p = fromColsOneMatrix g := fromCols_submatrix_eq_gt e g
    have h8 : aux23 (fromColsOneMatrix g') (aux23 p S) = aux23 (fromColsOneMatrix g) S := by rw [aux_eq_aux_mul2, hmul]
    have h9 : FinSystem.dimOf (aux23 p S) = FinSystem.dimOf S := by
      refine le_antisymm (dimOf_eq_map_le_dimOf _ S) ?_
      rw [← hlg, ← h8]
      exact dimOf_eq_map_le_dimOf _ _
    obtain ⟨X₁, hX, x2⟩ := ih (Fin n) (Fintype.card_fin n) g' (aux23 p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [h8, hlg, h9])
      (by
        rw [h8]
        convert h using 2 with k
        rw [eq_none_eq_zero e g k, add_assoc])
    have h6 := AbsNilFintype.step (eqElimInl e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [eqElimInl] using hab k (e none) (by simpa using hj))
      (by convert x2 using 1 <;> funext j <;> cases j <;> simp [eqElimInl])
    refine ⟨A.sumPrimesOfReal p S + X₁, ?_, ?_⟩
    · calc X + A.sumPrimesOfReal (fromColsOneMatrix g) S
          ≤ X + (A.sumPrimesOfReal (fromColsOneMatrix g') (aux23 p S) + A.sumPrimesOfReal p S) := by
            rw [← hmul]
            exact add_le_add_right (sumPrimes_mul_le_sumPrimes _ _ S) _
        _ = A.sumPrimesOfReal p S + (X + A.sumPrimesOfReal (fromColsOneMatrix g') (aux23 p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, h9] at h6
      simpa [eqElimInl] using h6

open Classical in
def fromBlocksOneZero (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (eqInrOne κ μ)

omit [Fintype κ] in
theorem actOn_castMat_fromBlocks_eq (x : ι ⊕ μ → A.M.W) : actOn A.M.W (castMat ℚ (fromBlocksOneZero ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [actOn_eq_sum_smul, fromBlocksOneZero, eqInrOne, Matrix.one_apply]

theorem fromBlocks_transpose_mul_fromBlocks [DecidableEq ι] [DecidableEq μ] : (fromBlocksOneZero ι κ μ).transpose * fromBlocksOneZero ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, fromBlocksOneZero, eqInrOne, Matrix.one_apply, eq_comm]

theorem fromCols_fromRows_zero_matrix [DecidableEq μ] (g : Matrix κ ι ℤ) :
    fromColsOneMatrix (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * fromBlocksOneZero ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, fromColsOneMatrix, fromBlocksOneZero, eqInrOne, Matrix.one_apply, eq_comm]

theorem aux_fromBlocks_aux_eq (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    aux23 (fromBlocksOneZero ι κ μ) (aux51 S S') = aux51 S (aux51 (⊥ : A.M.Sub κ) S') := by
  refine eq182 fun z => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_castMat_fromBlocks_eq]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem aux_fromBlocks_zero_aux_eq_aux [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    aux23 (Matrix.fromBlocks g 0 0 1) (aux51 S S') = aux51 (aux23 g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, actOn A.M.W (castMat ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (actOn A.M.W (castMat ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [actOn_eq_sum_smul, Matrix.one_apply]
  refine eq182 fun z => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem aux_sumAssoc_aux_eq_aux (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    aux21 (Equiv.sumAssoc ι κ μ).symm (aux51 S (aux51 T S')) = aux51 (aux51 S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, actOn A.M.W (eqOneZero ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [actOn_eq_sum_smul, eqOneZero, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine eq182 fun z => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem sum_log_one_add (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + fn27 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = sumLogOne g := by
  simp [sumLogOne, fn27, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem sub_sumLog {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.AbsNilFintype (κ ⊕ μ) (aux51 (aux23 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.sumPrimesOfReal g S ≤ X' ∧ y - sumLogOne g ≤ y' ∧
      A.AbsNilFintype ((ι ⊕ κ) ⊕ μ) (aux51 (aux51 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := fromColsOneMatrix (Matrix.fromRows g 0) with ht
  have hnew : aux23 t (aux51 S (aux51 ⊥ S')) = aux51 (aux23 g S) S' := by
    rw [← aux_fromBlocks_aux_eq, aux_eq_aux_mul2, fromCols_fromRows_zero_matrix, aux_fromBlocks_zero_aux_eq_aux]
  have hlg : FinSystem.dimOf (aux23 t (aux51 S (aux51 ⊥ S'))) = FinSystem.dimOf (aux51 S (aux51 (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, FinSystem.dimOf_oplus_sub_eq, FinSystem.dimOf_oplus_sub_eq, FinSystem.dimOf_oplus_sub_eq, FinSystem.dimOf_bot_sub_eq, zero_add, dimOf_aux_eq_dimOf hg]
  have h8 : A.sumPrimesOfReal g S ≤ A.sumPrimesOfReal t (aux51 S (aux51 ⊥ S')) := by
    calc A.sumPrimesOfReal g S = A.sumPrimesOfReal (t * fromBlocksOneZero ι κ μ) (aux51 S S') := by
          simp [ht, fromCols_fromRows_zero_matrix, sumPrimesOfReal, relIncl_fromBlocks_zero_aux, relIncl_eq_zero _ (Matrix.one_mul 1)]
      _ ≤ _ := sumPrimes_mul_le_sumPrimes _ _ _
      _ = _ := by rw [sumPrimes_eq_zero fromBlocks_transpose_mul_fromBlocks, add_zero, aux_fromBlocks_aux_eq]
  obtain ⟨y', hy, h9⟩ := h.count2 (fn27 (Matrix.fromRows g 0))
  rw [sum_log_one_add] at hy
  rw [← hnew] at h9
  obtain ⟨X', hX, x2⟩ := add_sumPrimes_fromCols_le _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg h9
  refine ⟨X', y', (add_le_add_right h8 _).trans hX, hy, ?_⟩
  have := x2.aux21 (Equiv.sumAssoc ι κ μ).symm
  rw [aux_sumAssoc_aux_eq_aux] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end NSActOnCast
end CoreLib
