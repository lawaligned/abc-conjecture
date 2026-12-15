import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldFintypeDefFieldImp
import Arithmetic.ExplicitBounds.NSEvalOptionEq.SumMemSupportMonomialSingle
import Arithmetic.ExplicitBounds.NSAbsFinEq.FieldNumber

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSEvalOptionEq _root_.AbcStatement2
  NumberField Height MvPolynomial Module

private def sumMemSupportCoeff {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem sumMem_eq_sum_mem_coeff2 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : sumMemSupportCoeff P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem add_add3 {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeff (P + Q) ≤ sumMemSupportCoeff P + sumMemSupportCoeff Q := by
  classical
  set S := P.support ∪ Q.support
  rw [sumMem_eq_sum_mem_coeff2 (P + Q) (support_add), sumMem_eq_sum_mem_coeff2 P Finset.subset_union_left,
    sumMem_eq_sum_mem_coeff2 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_mem_sum_mem2 {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    sumMemSupportCoeff (∑ s ∈ S, f s) ≤ ∑ s ∈ S, sumMemSupportCoeff (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sumMemSupportCoeff]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (add_add3 _ _).trans (by linarith)

private theorem sumMem_monomial_eq2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    sumMemSupportCoeff (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [sumMemSupportCoeff, hc]
  · simp [sumMemSupportCoeff, support_monomial, hc, coeff_monomial]

private theorem sumMem_le_sumMem2 {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    sumMemSupportCoeff (NSEvalOptionEq.sumMemSupportMonomialSingle D b) ≤ sumMemSupportCoeff b := by
  classical
  refine (sum_mem_sum_mem2 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, sumMem_monomial_eq2]

private theorem logHeight_le_sum_logHeight₁_2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (NS256.NSAbsFinEq.logHeight_le_sum_logHeight₁ (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem logHeight₁_le_finrank_mul_log_add_mul {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) (h6 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => NSEvalOptionEq.sumMemSupportMonomialSingle g (![p, q] j)
  have hb : ∀ j, Bounded2 g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (NSEvalOptionEq.sumMem_isHomogeneous3 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have h8 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, NSEvalOptionEq.eval₂_option_eq_gt]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (sumMem_le_sumMem2 g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold sumMemSupportCoeff
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := NSEvalOptionEq.max_mulHeightBound_eq_gt (F := F) h (one_le_pow₀
      (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have h9 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (logHeight_le_sum_logHeight₁_2 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff h6, mul_comm, hx]
  rw [h8] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem le_addPow (a b : ℕ) : b ≤ addPowAdd a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem predImp7 : PredImpFieldNumberDefPredImpEq := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, h6, hx⟩
  have fn99 : ∀ b, id b ≤ G b := fun b => (le_addPow a b).trans (hs.1.2 b)
  have h8 : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le fn99 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := logHeight₁_le_finrank_mul_log_add_mul w hp hq h6 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have h9 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg h9) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right h8 (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end ExplicitBounds2.NS393.NSFieldAlgebraMv
