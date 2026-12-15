module

public import Arithmetic.CoreLib.ModP.BoxProdFinMul
public import Arithmetic.CoreLib.ProjLine.LawOnEqLawOn

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {I : Type} [Fintype I]

theorem ImpIdemMul.spread_sub_le_mul (F : ImpIdemMul M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.Pred51 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    ModularVal.spread (F.eq53 (-x) (F.eq53 w' Y)) (F.eq53 c' (F.eq53 (-x) (F.eq53 w Y))) ≤ 4 * val (F.E B) +
      2 * (sumMemTheorem (fun n => F.E {k | n ≤ (-x) k}) s (F.eq53 (-x) (F.eq53 w' Y)) -
        sumMemTheorem (fun n => F.E {k | n ≤ (-x) k}) s (F.eq53 (-x) (F.eq53 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have imp2 := ImpIdemMul.spread_le_mul2 hY H
  have dist_le_mul5 := ImpIdemMul.spread_le_mul2 hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.spread_le_spread6 (-x) _ _).trans imp2
  have h₂ := F.spread_le_mul_sumMem (-x) w' (F.eq53 w Y) s hs
  have h₃ := (sumMem_sub_sumMem_le (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left imp2 card)
  have h₄ := (sumMem_sub_sumMem_le (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left dist_le_mul5 card)
  have h₅ := F.sumMem_eq_gt_le w (F.eq53 w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [ImpIdemMul.eq437 (F.pred_sub x _) hc', F.sumMem_eq_gt_abs, F.sumMem_eq_gt_abs]
  rw [ModularVal.spread_eq_spread2] at h₁
  linarith [ModularVal.le_add18 (F.eq53 (-x) (F.eq53 w' Y)) (F.eq53 (-x) (F.eq53 w' (F.eq53 w Y)))
    (F.eq53 w' (F.eq53 (-x) (F.eq53 w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def powPow_posOut (i : ℕ) : Struct34 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem powPow_one_frobIter_add (f i : ℕ) (s : OnePoint K) :
    (powPow_posOut K p i).up 1 ((Struct34.frobIter K p).fn21 (f + i) s) = (Struct34.frobIter K p).fn21 f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem frobIter_zero_eq_zero (f : ℕ) : (Struct34.frobIter K p).fn21 f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem powPow_one_zero_eq (i : ℕ) : (powPow_posOut K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem add_zero_gen_frobIter (f i : ℕ) {X : SatIsSaturatedNamespace M} (hX : X.BddAboveRangeEq) (c : ProjLine.OppositePair M) :
    Pred36.eq47 (f + i) (0 : K) c (Pred36.gen (Struct34.frobIter K p) f X hX) = (X.pull (powPow_posOut K p i)).fn275 (ptMatrix (0 : K)) c := by
  have det : (ptMatrix ((0 : K) : OnePoint K)).det ≠ 0 := by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  have hX' : (X.pull (powPow_posOut K p i)).BddAboveRangeEq := (X.pull_eq3 _).2.1.2 hX
  have e : Pred36.gen (Struct34.frobIter K p) f X hX = Pred36.gen (Struct34.frobIter K p) (f + i + 0) _ hX' := Pred36.ext fun s => by
    change X.eq20 _ = (X.pull (powPow_posOut K p i)).eq20 _
    rw [SatIsSaturatedNamespace.pull_eq_one _ _ _ (ne_zero34 _), ← Struct34.pointOf_one_eq_pointOf, add_zero, powPow_one_frobIter_add]
  rw [e, Pred36.gen_add_eq_ptMatrix, frobIter_zero_eq_zero]
  exact SatIsSaturatedNamespace.eq542 det _ c det (one_smul K _).symm _ 0 (by simp [OppositePair.smul]) (by simp [OppositePair.smul])
theorem ImpIdemMul.add_zero_gen_frobIter_eq_sub_boxProd {F : ImpIdemMul M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : SatIsSaturatedNamespace M}
    (hX : X.BddAboveRangeEq) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : ProjLine.OppositePair M}
    (hc : F.Struct41 c fun k => (p ^ i : ℕ) * x k + w k) : Pred36.eq47 (f + i) (0 : K) c (Pred36.gen (Struct34.frobIter K p) f X hX) =
      F.eq53 (-x) (F.eq53 w (F.boxProdFinMul x R (X.fn125 (ptMatrix (0 : K)) _))) := by
  rw [add_zero_gen_frobIter, ImpIdemMul.pull_ptMatrix_eq_ptMatrix_one hx X (powPow_posOut K p i) _ hw hc, powPow_one_zero_eq]
end CoreLib.ModP.NSImpIdemMul
