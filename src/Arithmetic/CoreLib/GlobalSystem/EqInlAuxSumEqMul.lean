module

public import Arithmetic.CoreLib.GlobalSystem.EqElimEq
public import Arithmetic.CoreLib.GlobalSystem.SumPrimesNe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
namespace NSEq5
variable {A : GlobalSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev blockDiagonalEqGt (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem actOn_castMat_blockDiagonal_eq (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    actOn A.M.W (castMat ℚ (blockDiagonalEqGt n t)) x (k, j) = actOn A.M.W (castMat ℚ t) (fun i => x (i, j)) k := by
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem aux_blockDiagonal_aux_eq (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux23 (blockDiagonalEqGt n t) (aux10 n S) = aux10 n (aux23 t S) :=
  eq182 fun x => by
    simp only [mem_map_one_iff_exists_mem_one, mem_piProd_one_iff_eq_gt]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (actOn_castMat_blockDiagonal_eq n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [actOn_castMat_blockDiagonal_eq]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem injective_blockDiagonal_mulVec (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (blockDiagonalEqGt n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem log_abs_blockDiagonal_abs (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : blockDiagonalEqGt n t p q ≠ 0) : Real.log |(blockDiagonalEqGt n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem sumLog_blockDiagonal_eq_mul (n : ℕ) (t : Matrix κ ι ℤ) : sumLogOne (blockDiagonalEqGt n t) = n * sumLogOne t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => blockDiagonalEqGt n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold sumLogOne
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem sumPrimes_aux_eq_sumPrimes {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.sumPrimesOfReal t' (aux21 e S) = A.sumPrimesOfReal t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, sumPrimesOfReal, relIncl_submatrix_symm_aux]

theorem sumPrimes_fromBlocks_zero_aux (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.sumPrimesOfReal (Matrix.fromBlocks t 0 0 t') (aux51 S S') = A.sumPrimesOfReal t S + A.sumPrimesOfReal t' S' := by
  simp only [sumPrimesOfReal, relIncl_fromBlocks_zero_aux, mul_add, ENNReal.tsum_add]

theorem sumPrimes_blockDiagonal_aux_eq (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.sumPrimesOfReal (blockDiagonalEqGt n t) (aux10 n S) = n * A.sumPrimesOfReal t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.relInclOfMap ℓ (blockDiagonalEqGt 0 t) (aux10 0 S) = 0 :=
      relIncl_eq_zero ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [sumPrimesOfReal, h]
  | succ n ih =>
    have h := sumPrimes_aux_eq_sumPrimes (eqElimEq ι n) (eqElimEq κ n) (t := Matrix.fromBlocks t 0 0 (blockDiagonalEqGt n t))
      (t' := blockDiagonalEqGt (n + 1) t) ?_ (aux51 S (aux10 n S))
    · rw [aux_eqElim_aux_zero fun _ => S, sumPrimes_fromBlocks_zero_aux, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [eqElimEq, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem struct_aux (n : ℕ) {S : A.M.Sub ι} (h : A.Struct70 S) : A.Struct70 (aux10 n S) := struct_piProd_sub fun _ => h

theorem Eq2.existsFin5 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Eq2 S S') {α s : ℝ} (hs : A.ExistsFinImp5 S α s) :
    A.ExistsFinImp5 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.aux21 e

theorem existsFin_aux_add_mul {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.Struct70 S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.ExistsFinImp5 (aux10 n (aux23 g S)) (α - r) s) :
    A.ExistsFinImp5 (aux10 n S) α (s + n * A.fn119 g S - n * sumLogOne g) := by
  rw [← aux_blockDiagonal_aux_eq] at h
  have := ExistsFinImp5.sub_sumLog (α := α) (injective_blockDiagonal_mulVec n hg) (fun p q hpq => (log_abs_blockDiagonal_abs n hr p q hpq).trans (by simp)) h
  rwa [sumPrimes_blockDiagonal_aux_eq, sumLog_blockDiagonal_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← eq369 (sumPrimes_ne g hS)] at this

def auxSumProdDistribFin (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  aux21 (Equiv.sumProdDistrib ι κ (Fin n)) (aux10 n S)

theorem aux_auxSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : Eq2 (aux10 n S) (auxSumProdDistribFin n S) := ⟨_, rfl⟩

theorem struct_auxSum (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Struct70 S) : A.Struct70 (auxSumProdDistribFin n S) :=
  struct_map_sub _ (struct_aux n h)

theorem elim_mem_auxSum_one (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (auxSumProdDistribFin n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [auxSumProdDistribFin, mem_aux_one_iff_mem, mem_piProd_one_iff_eq_gt]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem flat_auxSum_eq_aux (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (auxSumProdDistribFin n S) = aux10 n (flat S) :=
  eq182 fun x => by simp only [mem_flat_one_iff_elim, elim_mem_auxSum_one, mem_piProd_one_iff_eq_gt]

theorem aux_auxSum_eq_aux (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : aux50 (auxSumProdDistribFin n S) = aux10 n (aux50 S) :=
  eq182 fun x => by
    simp only [mem_aux_one_iff_exists_elim_mem, elim_mem_auxSum_one, mem_piProd_one_iff_eq_gt]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem eqInl_auxSum_eq_mul (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Struct70 S) :
    A.fn119 (eqInlOne _ _) (auxSumProdDistribFin n S) = n * A.fn119 (eqInlOne ι κ) S := by
  rw [eq369 (sumPrimes_ne _ (struct_auxSum n h)), eq369 (sumPrimes_ne _ h), auxSumProdDistribFin,
    sumPrimes_aux_eq_sumPrimes _ (.refl _) (t := blockDiagonalEqGt n (eqInlOne ι κ)), sumPrimes_blockDiagonal_aux_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [eqInlOne, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [eqInlOne, Matrix.blockDiagonal_apply]

end NSEq5
end GlobalSystem
end CoreLib
