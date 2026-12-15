import Arithmetic.Roth.EvalDefDefFact
import Arithmetic.FintypeCardLe
import Arithmetic.Core.FintypeCardLe

section

noncomputable section
namespace ExplicitBounds2.NSAbsLeCoefficient
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem zero_le_log (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (fn205 Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [fn205, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold fn205
    exact h1.trans
        (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem zero_le_maxAbs2 (a b : ℕ) (x y : ℤ) : 0 ≤ maxAbsPow a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem pred33 {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β)
    (h8 : 1 ≤ C0)
    (h9 : 0 ≤ C1) (h : Pred66 a b δ β' C0 C1 Φ) : Pred66 a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := zero_le_log Φ
  have h10 : 1 ≤ Real.log (maxAbsPow a b x y) := le_trans (by nlinarith [mul_nonneg h9 hL]) hX
  have hpos : 0 < maxAbsPow a b x y := by
    rcases (zero_le_maxAbs2 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h10; linarith
  have hX1 : 1 ≤ maxAbsPow a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem zeroLt18 (h : ZeroLtImpLeSub) : ZeroLtImp8 := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (fn205 Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem intCriterion_fin_unit_one (hC : NS456.Core.FintypeCardLe3) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, IntCriterion (Fin 3) Unit Unit 2 1 k J₀ Q :=
  hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
    (by omega)

theorem zeroLt16 (hP : ZeroLtImp11) (hL : ZeroLtImp7)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, IntCriterion (Fin 3) Unit Unit 2 1 k J₀ Q) : ZeroLtImpLeSub := by
  intro a b δ β hβ x2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => pred33 hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.le24⟩ hd⟩

theorem pred_one_div_add {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (hP : ZeroLtImp11) (hL : ZeroLtImp7)
    {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - sqrtMulAdd a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : Data2 a b δ Φ) :
    Pred66 a b δ (1 / ((n : ℝ) + 1)) (addOneDefAddOneImp B a b δ n) (addOneDef B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.le24 hn
  have h8 : 3 ≤ addMulAddAdd δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (addMulAddAdd δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
        (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.le24 hG hN hC Φ hΦ
  simpa [addOneDefAddOneImp, addOneDef] using this

theorem oneDiv_addOne {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (hP : ZeroLtImp11)
    (hL : ZeroLtImp7) : OneDivAdd2 (addOneDefAddOneImp B) (addOneDef B) :=
  fun _ _ _ _ hn Φ hΦ => pred_one_div_add hB hP hL hn Φ hΦ

theorem computable_eq_gt_addMul : Computable fun q : ℕ × ℕ × ℕ × ℕ => addMulAddAdd q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add hδ (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 3) hδ) (computable_eq_gt 4)) (computable_eq_gt_add hn (computable_eq_gt 1)))) (computable_eq_gt 2))
      (computable_eq_gt 8)

theorem computable_eq_gt_addMul_one : Computable fun q : ℕ × ℕ => addMulAddAdd q.1 q.2 :=
  computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add Computable.fst (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 3) Computable.fst) (computable_eq_gt 4))
    (computable_eq_gt_add Computable.snd (computable_eq_gt 1)))) (computable_eq_gt 2)) (computable_eq_gt 8)

theorem existsImp16 {B : ℕ → ℕ} (arg3 : Computable B) (h : OneDivAdd2 (addOneDefAddOneImp B) (addOneDef B)) : ExistsImpComputable9 := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => addOneDefAddOneImp B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_eq_gt_add
      (arg3.comp computable_eq_gt_addMul) (computable_eq_gt 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => addOneDef B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_eq_gt_add
      (arg3.comp computable_eq_gt_addMul) (computable_eq_gt 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem existsImp27 {B : ℕ → ℕ} (arg3 : Computable B)
    (h : LeImpOneDivAdd (oneAddMul (addOneDefAddOneImp B)) (oneAddMulAddOne (addOneDef B))) : ExistsImpComputableAndComputable := by
  have c0 : Computable fun q : ℕ × ℕ => oneAddMul (addOneDefAddOneImp B) q.1 q.2 :=
    computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (arg3.comp computable_eq_gt_addMul_one) (computable_eq_gt 1)) (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 4) Computable.fst)
        (computable_eq_gt_add Computable.snd (computable_eq_gt 1))))
      (computable_eq_gt 4)
  have c1 : Computable fun q : ℕ × ℕ => oneAddMulAddOne (addOneDef B) q.1 q.2 :=
    computable_eq_gt_add (computable_eq_gt_add (arg3.comp computable_eq_gt_addMul_one) (computable_eq_gt 1))
        (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 4) (computable_eq_gt_add Computable.fst (computable_eq_gt 1)))
      (computable_eq_gt_add Computable.snd (computable_eq_gt 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem sub_mul_sqrtDiv_eq (β : ℝ) : 6 - 2 * sqrtDivAdd β = 6 - Real.sqrt 30 - β := by
  unfold sqrtDivAdd
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  linarith

theorem finImp17 {β r3 : ℝ} (hX : PowNePow β r3) : FinImpOnePow β r3 := by
  intro c x y hD hF x2
  have hs := mul_onePow_pow_sub c x y
  have h8 : 4 * onePowSub c x y ^ 3 ≠ mulZeroPow c x y ^ 2 := by
    intro he
    have h0 : 27 * onePowMul c * zeroMulPow c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (onePowSub c x y) (mulZeroPow c x y)).2 h8 x2
  have e2 : ((4 * onePowSub c x y ^ 3 - mulZeroPow c x y ^ 2 : ℤ) : ℝ) = 27 * (onePowMul c : ℝ) *
      (zeroMulPow c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [sub_mul_sqrtDiv_eq]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (zeroMulPow c x y : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem zeroLt34 (h : ZeroLtImp13) : ZeroLtImp12 :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => finImp17 hX

theorem and_oneDiv {r3 : ℕ → ℕ} (hH : OneDivAdd r3)
    (h6 : ZeroLtImp15) : Le3 r3 ∧ OneDivAddOneLe r3 := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := finImp17 (hH n hn)
    exact ⟨hf, (h6 _ _ (by positivity) hn hf).1⟩
  · exact (h6 _ _ (by positivity) hn (finImp17 (hH n hn))).2

theorem zeroLt_and_zeroLt (h : ZeroLtImp12) (h6 : ZeroLtImp15) : ZeroLtImp10 ∧ ZeroLtImp9 :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun r3 hX => (h6 β r3 hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun r3 hX => (h6 β r3 hβ hβ' hX).2⟩

end ExplicitBounds2.NSAbsLeCoefficient
