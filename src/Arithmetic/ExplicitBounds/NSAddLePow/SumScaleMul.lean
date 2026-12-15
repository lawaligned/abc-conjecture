import Arithmetic.ExplicitBounds.NSAddLePow.PowMulAddFactorialPow
import Arithmetic.ExplicitBounds.NSAddLePow.SumAevalPderiv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open MvPolynomial NSAevalEqGt2

private abbrev DivAevalNeZeroAbbrev {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev Pred39 {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ DivAevalNeZeroAbbrev a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if fn80 S i = 0 then 1 else 0

private def fn128 (i : Fin r) : MvPolynomial (Fin s ⊕ Pred39 r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def eqnSumEq (i : Fin r) : MvPolynomial (Fin s ⊕ Pred39 r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * fn128 S ξ i ^ k

private def sumScaleMul (l : Fin d) : MvPolynomial (Fin s ⊕ Pred39 r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * fn128 S ξ i

private def field12 (c : ℕ) : Pred39 r a ξ → MvPolynomial (Fin s ⊕ Pred39 r a ξ) ℤ
  | .inl i => eqnSumEq S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (sumScaleMul S ξ)
                       (NSAevalEqGt2.fn14 S.scale c (ξ k.1))

private def eqEq4 : Fin s ⊕ Pred39 r a ξ → ℚ
  | .inl j => S.fn150 j
  | .inr (.inl i) => fn80 S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def tangent2 (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ Pred39 r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * rightInlAdd S w j l

private def fn75 (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.fn150 P * (k * fn80 S i ^ (k - 1))

private theorem eq_eqn_eval₂_aeval (i : Fin r) :
    fn75 S i = (S.eqn i).derivative.eval₂ (aeval S.fn150).toRingHom (fn80 S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, fn75,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem sum_right_mul_sum_left_mul_eq (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem aeval_eqEq_eq (i : Fin r) : aeval (eqEq4 S ξ) (fn128 S ξ i) = fn80 S i := by
  simp [fn128, eqEq4]

private theorem aeval_eqEq_rename_inl (P : MvPolynomial (Fin s) ℤ) :
    aeval (eqEq4 S ξ) (rename Sum.inl P) = aeval S.fn150 P := by
  rw [aeval_rename]
  rfl

private theorem aeval_eqEq_sumScale_eq (l : Fin d) : aeval (eqEq4 S ξ) (sumScaleMul S ξ l) = S.scale * a l := by
  rw [← sum_right_mul_sum_left_mul_eq S l, Fintype.sum_sum_type]
  simp only [sumScaleMul, map_add, map_sum, map_mul, map_intCast, aeval_X, aeval_eqEq_eq,
    eq_intCast, eqEq4, NSEq.Struct43.fn150, fn80, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem aeval_eqEq_eqnSum_eq (i : Fin r) : aeval (eqEq4 S ξ) (eqnSumEq S ξ i) = 0 := by
  have h := (S.eqnMonicAnd i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [eqnSumEq, Polynomial.sum_def, map_sum, map_mul, map_pow, aeval_eqEq_rename_inl,
      aeval_eqEq_eq]
  exact h

private theorem sumAeval_eqEq_eqnSum_eq (v : Fin s ⊕ Pred39 r a ξ → ℚ) (i : Fin r) :
    sumAevalPderiv (eqEq4 S ξ) v (eqnSumEq S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.fn150 (pderiv l P) * v (.inl l)) * fn80 S
        i ^ k) + fn75 S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      sumAevalPderiv (eqEq4 S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.fn150 (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ Pred39 r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => eqEq4 S ξ (Sum.inl m)) = S.fn150 := funext fun _ => rfl
    rw [sumAeval_aeval_eq_sum]
    simp only [aeval_X, sumAeval_eq, hp]
  have hs : sumAevalPderiv (eqEq4 S ξ) v (fn128 S ξ i) = v (.inr (.inl i)) := by
    rw [fn128, sumAeval_sub_eq_sumAeval, sumAeval_eq, sumAeval_eq_zero, sub_zero]
  simp only [eqnSumEq, fn75, Polynomial.sum_def, sumAeval_sum_mem_eq, sumAeval_mul_eq_aeval, sumAeval_pow_eq_mul, hr, hs,
    map_pow, aeval_eqEq_rename_inl, aeval_eqEq_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem sumAeval_eqEq_sumScale_eq (v : Fin s ⊕ Pred39 r a ξ → ℚ) (l : Fin d) :
    sumAevalPderiv (eqEq4 S ξ) v (sumScaleMul S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [sumScaleMul, fn128, sumAeval_add_eq_sumAeval, sumAeval_sum_mem_eq, sumAeval_mul_eq_mul, sumAeval_sub_eq_sumAeval, sumAeval_eq,
    sumAeval_eq_zero, sub_zero]
  push_cast
  rfl

private theorem aeval_eqEq_field_eq {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : Pred39 r a ξ) :
    aeval (eqEq4 S ξ) (field12 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aeval_eqEq_eqnSum_eq S ξ i
  · simp [field12, eqEq4]
  · simp only [field12, map_sub, map_mul, aeval_C, aeval_X, aeval_subst_eq, aeval_eqEq_sumScale_eq, eqEq4]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aeval_eq_gt_algebraMap _ (hξ k.1)]
    simp

private theorem sumAeval_eqEq_field_inr (c : ℕ) (v : Fin s ⊕ Pred39 r a ξ → ℚ) (k : DivAevalNeZeroAbbrev a ξ) :
    sumAevalPderiv (eqEq4 S ξ) v (field12 S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (NSAevalEqGt2.fn14 S.scale c (ξ k.1))) * sumAevalPderiv (eqEq4 S ξ) v (sumScaleMul S
            ξ l) := by
  simp only [field12, sumAeval_sub_eq_sumAeval, sumAeval_mul_eq_mul, sumAeval_eq, sumAeval_aeval_eq_sum, aeval_eqEq_sumScale_eq]
  push_cast
  rfl

private theorem sumAeval_eqEq_tangent2_sumScale (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    sumAevalPderiv (eqEq4 S ξ) (tangent2 S ξ w j) (sumScaleMul S ξ l) = S.scale * rightInlAdd S w j l := by
  rw [sumAeval_eqEq_sumScale_eq]
  simp only [tangent2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    rightInlAdd, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem sumAeval_eqEq_tangent2_field {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : EqnEval₂Aeval S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : Pred39 r a ξ) :
    sumAevalPderiv (eqEq4 S ξ) (tangent2 S ξ w j) (field12 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [field12, sumAeval_eqEq_eqnSum_eq, eq_eqn_eval₂_aeval]
    simp only [tangent2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [field12, sumAeval_sub_eq_sumAeval, sumAeval_eq, sumAeval_eq_zero]
    simp [tangent2]
  · rw [sumAeval_eqEq_field_inr]
    simp only [sumAeval_eqEq_tangent2_sumScale S ξ w hq]
    rw [sum_aeval_eq_gt _ (hξ k.1)]
    simp [tangent2]

private theorem aeval_eqEq_pderiv_inr (c : ℕ) (i j : Pred39 r a ξ) :
    aeval (eqEq4 S ξ) (pderiv (.inr j) (field12 S ξ c i)) =
      sumAevalPderiv (eqEq4 S ξ) (fun l => if l = .inr j then 1 else 0) (field12 S ξ c i) :=
  (sumAeval_eq_gt_eq _ _ _).symm

private theorem aeval_eqEq_eqGt_field (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : EqnEval₂Aeval S w)
    (hq : S.scale ≠ 0) :
    aeval (eqEq4 S ξ) (NS393.Zero4.eqGt (field12 S ξ c)) ≠ 0 := by
  rw [NS393.Zero4.eqGt, AlgHom.map_det]
  set M := (aeval (eqEq4 S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (field12 S ξ c i)) with h9
  have hM : ∀ i j, M i j = sumAevalPderiv (eqEq4 S ξ) (fun l => if l = .inr j then 1 else 0)
      (field12 S ξ c i) := by
    intro i j
    rw [h9, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_eqEq_pderiv_inr]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, field12, sumAeval_eqEq_eqnSum_eq, Polynomial.sum_def]
  have h10 : M.toBlocks₁₁ = Matrix.diagonal (fn75 S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, field12, sumAeval_eqEq_eqnSum_eq, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have h11 : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, field12, sumAeval_sub_eq_sumAeval,
      sumAeval_eq, sumAeval_eq_zero]
    simp
  have h14 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, field12, sumAeval_sub_eq_sumAeval,
      sumAeval_eq, sumAeval_eq_zero]
    simp
  have h15 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, sumAeval_eqEq_field_inr, sumAeval_eqEq_sumScale_eq]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h10, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, h11, Matrix.det_fromBlocks_zero₁₂, h14, h15,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [eq_eqn_eval₂_aeval]
  exact (hS i).1

private theorem shift_natAbs_le_one2 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem totalDegree_le_one_and (i : Fin r) : (fn128 S ξ i).totalDegree ≤ 1 ∧
    ExplicitBounds2.sumMemSupportCoeffNatAbs (fn128 S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (sumMem_sub_le_sumMem3 _ _).trans ?_⟩
  rw [sumMem_mvPolynomial_eq_natAbs3, sumMem_mvPolynomial_eq_one2]
  have := shift_natAbs_le_one2 S i
  omega

private theorem eqnSum_totalDegree_le_mul (hY : 2 ≤ Y) (i : Fin r) :
    (eqnSumEq S ξ i).totalDegree ≤ 2 * b ∧ ExplicitBounds2.sumMemSupportCoeffNatAbs (eqnSumEq S ξ i) ≤ Y ^ (3 * b) := by
  have h9 := (S.eqnMonicAnd i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans h9.1
  have h10 := totalDegree_le_one_and S ξ i
  rw [eqnSumEq, Polynomial.sum_def]
  constructor
  · refine sum_mem_totalDegree_le _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ Pred39 r a ξ)
        ((S.eqn i).coeff k)).trans (h9.2 k).1
    have h2 := (totalDegree_pow (fn128 S ξ i) k).trans (Nat.mul_le_mul_left k h10.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [h9.1])
    refine (sumMem_sum_mem_le _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (ExplicitBounds2.sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [sumMem_rename_eq_sumMem Sum.inl_injective]
        exact (h9.2 k).2
      · exact (ExplicitBounds2.sumMem_pow_le_sumMem_pow2 _ _).trans ((Nat.pow_le_pow_left (h10.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem sumScale_totalDegree_le_one (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (sumScaleMul S ξ l).totalDegree ≤ 1 ∧ ExplicitBounds2.sumMemSupportCoeffNatAbs (sumScaleMul S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.scaleNeZero.2
  have hR := S.inv.2.2.2
  have h6 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (sum_mem_totalDegree_le _ _ fun k _ => mul_mvPolynomial_totalDegree_le_one _ _)
      (sum_mem_totalDegree_le _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (totalDegree_le_one_and S ξ i).1
  · have h1 : ExplicitBounds2.sumMemSupportCoeffNatAbs (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ Pred39 r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (sumMem_sum_mem_le _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [sumMem_mul_mvPolynomial_eq, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : ExplicitBounds2.sumMemSupportCoeffNatAbs (∑ i, C (S.right l (.inr i)) * fn128 S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (sumMem_sum_mem_le _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (ExplicitBounds2.sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans ?_
      rw [sumMem_mvPolynomial_eq_natAbs3]
      have h3 := (totalDegree_le_one_and S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (ExplicitBounds2.sumMem_add_le_sumMem_add_sumMem2 _ _).trans ?_
    have h8 : d ≤ Y ^ b := hb.trans (ExplicitBounds2.le_pow18 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul h8 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem aeval_sumScale_scale_totalDegree (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : NSEq.Pred11 2 c P) :
    (aeval (sumScaleMul S ξ) (NSAevalEqGt2.fn14 S.scale c P)).totalDegree ≤ c ∧
      ExplicitBounds2.sumMemSupportCoeffNatAbs (aeval (sumScaleMul S ξ) (NSAevalEqGt2.fn14 S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.scaleNeZero.2
  have h6 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, NSEq.Pred11 (Y ^ (3 * b + 1)) 1 (sumScaleMul S ξ l) := fun l => by
    have := sumScale_totalDegree_le_one S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [NSAevalEqGt2.fn14, map_sum]
  constructor
  · exact sum_mem_totalDegree_le _ _ fun m hm' =>
        (NSEq.aeval_monomial_totalDegree_le _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (ExplicitBounds2.sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (NSEq.aeval_monomial_totalDegree_le _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right h6 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = ExplicitBounds2.sumMemSupportCoeffNatAbs P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [ExplicitBounds2.sumMemSupportCoeffNatAbs, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem pred_mul_add_one (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, NSEq.Pred11 2 c (ξ i))
    (i : Pred39 r a ξ) : NSEq.Pred11 Y (4 * (c + 1) * (b + 1)) (field12 S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := eqnSum_totalDegree_le_mul S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (sumMem_sub_le_sumMem3 _ _).trans ?_⟩
    rw [sumMem_mvPolynomial_eq_natAbs3, sumMem_mvPolynomial_eq_one2]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := aeval_sumScale_scale_totalDegree S ξ hY hd hb _ (hξ k.1)
    have hq := S.scaleNeZero.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((mul_mvPolynomial_totalDegree_le_one _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (sumMem_sub_le_sumMem3 _ _).trans ?_⟩
    rw [sumMem_mul_mvPolynomial_eq, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem eqEq_ne_zero2 (hc : ∀ i, S.fn150 i ≠ 0) (l : Fin s ⊕ Pred39 r a ξ) :
    eqEq4 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [eqEq4, shift]
    split_ifs with h <;> simp [h]
  · simp [eqEq4]
  · exact k.2

private theorem totalDegree_le_add_one (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, NSEq.Pred11 2 c (ξ i))
    (l : Fin s ⊕ Pred39 r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds2.sumMemSupportCoeffNatAbs P ≤ Y ^ (c + 3 * b + 1) ∧
      eqEq4 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.scaleNeZero.2
  have h8 : d ≤ Y ^ b := hb.trans (ExplicitBounds2.le_pow18 hY b)
  have h6 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      sum_mem_totalDegree_le _ _ fun l _ => (mul_mvPolynomial_totalDegree_le_one _ _).trans (by omega), ?_, ?_⟩
    · refine (sumMem_sum_mem_le _ _ (B := Y ^ b)
          fun l _ => by rw [sumMem_mul_mvPolynomial_eq]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ h8
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [eqEq4, NSEq.Struct43.fn150]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (sum_mem_totalDegree_le _ _ fun l _ =>
        (mul_mvPolynomial_totalDegree_le_one _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (ExplicitBounds2.sumMem_add_le_sumMem_add_sumMem2 _ _).trans ?_
      rw [sumMem_mvPolynomial_eq_natAbs3]
      have h1 : ExplicitBounds2.sumMemSupportCoeffNatAbs (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (sumMem_sum_mem_le _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [sumMem_mul_mvPolynomial_eq, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := shift_natAbs_le_one2 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ h8
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [eqEq4, fn80, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [eqEq4]⟩
    rw [sumMem_mvPolynomial_eq_natAbs3]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem finImp11 : FinImpStructFinImp := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.scaleNeZero.1
  have h9 : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : Pred39 r a ξ ≃ Fin (Fintype.card (Pred39 r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ Pred39 r a ξ ≃ Fin s ⊕ Fin (Fintype.card (Pred39 r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (eqEq4 S ξ ∘ σ.symm) ∘ σ = eqEq4 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (Pred39 r a ξ), fun i => rename σ (field12 S ξ c (e.symm i)),
    eqEq4 S ξ ∘ σ.symm, Matrix.of fun j u => tangent2 S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => eqEq_ne_zero2 S ξ hc _,
    ⟨fun j u => by simp [σ, tangent2], fun j i => ?_⟩, fun i => by simp [σ, eqEq4],
    fun k => ⟨by simp [σ, eqEq4], fun j => by simp [σ, tangent2]⟩, fun l =>
        totalDegree_le_add_one S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [Pred39, DivAevalNeZeroAbbrev, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := pred_mul_add_one S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (sumMem_rename_eq_sumMem σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact aeval_eqEq_field_eq S ξ h9 (e.symm i)
  · have key : aeval (eqEq4 S ξ ∘ σ.symm)
        (NS393.Zero4.eqGt fun i => rename σ (field12 S ξ c (e.symm i))) =
            aeval (eqEq4 S ξ) (NS393.Zero4.eqGt (field12 S ξ c)) := by
      rw [NS393.Zero4.eqGt, NS393.Zero4.eqGt, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (Pred39 r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact aeval_eqEq_eqGt_field S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact sumAeval_eqEq_tangent2_field S ξ w hS hq h9 j (e.symm i)

end ExplicitBounds2.NS393.NSAddLePow
