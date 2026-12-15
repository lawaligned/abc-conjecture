module

public import Arithmetic.CoreLib.Networks.ExistsFinPowerOfMul
import Arithmetic.CoreLib.Networks.SSupLe
import Arithmetic.CoreLib.NSAux.PowerOfEqSumFin

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : ImpZeroImp P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def fn56 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (sumProdMap A t x).coeff k

private theorem eq_sum_prod_coeff (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    fn56 A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [fn56, sumProdMap, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem defSum_le_defSum_add_mul_log_add (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (defSumLogStruct (fn56 A k t) y) ≤ F.val (defSumLogStruct t y) + F.g y * Real.log (N + 1) := by
  have h8 : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.zero_le8 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.impFintypeDecidableEqFintypeImp _ y fun u => hV.elim u, F.impFintypeDecidableEqFintypeImp t y fun u => hV.elim u]
    simpa using h8
  by_cases h0 : fn56 A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.zero_le29 _) h8
  have hsum : fn56 A k t = ∑ j : Fin (N + 1), (NSAux17.basisUnivTheorem j).coeff k •
      fn15 (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (NSAux17.fn144 j)) t := funext fun x => by
    have h9 : (sumProdMap A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [fn56, NSAux17.coeff_eq_sum_fin _ h9, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (NSAux17.sumProd_eval_eq_gt (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.sum_le7 _ y (s := F.val (defSumLogStruct t y)) (fun j _ => F.eq52 ((ExistsImpEq.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (h6 : 0 < G)
include hG h6

private theorem ExistsFinImp3.fn56 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : ExistsFinImp3 F ℓ G y T r) :
    ExistsFinImp3 F ℓ G y (fn56 A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map h6 (Networks.fn56 A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.padicNorm2 _ (eq_sum_prod_coeff A k t)) fun t => ?_).mono h6 (by simp)
  · simp only [eq_sum_prod_coeff, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (defSum_le_defSum_add_mul_log_add A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem ExistsFinImp3.absExists_le {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : LeSumEqGt A e S T) (h0 : S ≠ 0)
    (h : ExistsFinImp3 F ℓ G y T r) : absExistsZero F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine le45 (C := G) (n := D) fun n _ => ExistsFinImp3.mul_absExists_le h6 ?_ h0
  have hn := (h.powerOf h6 n).fn56 hG h6 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.powerOf n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG h6 in
theorem LeSumEqGt.polynomial_leSum_tensorProd {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : LeSumEqGt A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, LeSumEqGt B e (tensorProd S U) (tensorProd T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, leSum_iff_exists_polynomial.2 fun x => ?_⟩
  obtain ⟨q, hq, h8⟩ := leSum_iff_exists_polynomial.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [h8, tensorProd]⟩
  rw [← mul_assoc, ← hq, sumProdMap, sumProdMap, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, fn94⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [fn94]), zero_mul]
  · simp [tensorProd, mul_assoc]

end CoreLib.Networks
