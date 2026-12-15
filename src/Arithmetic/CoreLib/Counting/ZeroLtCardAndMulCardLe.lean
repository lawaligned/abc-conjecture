module

public import Arithmetic.CoreLib.Counting.FinElimEq
public import Arithmetic.CoreLib.Counting.AbsCondOneEqLe
import Arithmetic.CoreLib.Counting.FintypeZeroFinZeroOne
import Arithmetic.CoreLib.Counting.ZeroLtCardFinElim
import Arithmetic.CoreLib.Counting.FintypeZeroFinElimOneMul
import Arithmetic.CoreLib.Counting.ResetMulAdd

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop}

lemma ExistsFintypeZeroIsValid.aux37 : ExistsFintypeZeroIsValid hyp D D 0 1 1 := existsFintype_iff_exists_fintypeZero.2 fun c => ⟨c + 1, 0, FintypeZeroIsValidImpLeLeImp.aux37 c⟩

lemma ExistsFintypeZeroIsValid.trans {e e' l l' w w'} (h : ExistsFintypeZeroIsValid hyp D D' e l w) (h' : ExistsFintypeZeroIsValid hyp D' D'' e' l' w') (h6 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : ExistsFintypeZeroIsValid hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine existsFintype_iff_exists_fintypeZero.2 fun c => ?_
  obtain ⟨a, f, first⟩ := existsFintype_iff_exists_fintypeZero.1 h c
  obtain ⟨b, g, second⟩ := existsFintype_iff_exists_fintypeZero.1 h' a
  obtain ⟨m, t, hc⟩ := oneLe16 h6 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc h6 hw0.le hw⟩

theorem existsFintype_fin_zero_one (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : ExistsFintypeZeroIsValid hyp D (Σ _ : D, Fin r) 0 2 1 :=
  existsFintype_iff_exists_fintypeZero.2 fun c => (fintypeZero_fin_zero_one D hr c).imp fun t h => ⟨0, h⟩

theorem zero_lt_card_and (hh : ∀ 𝓕 p j, hyp 𝓕 p j → ExistsExistsBoolAnd 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    ExistsFintypeZeroIsValid hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := zero_lt_card_finElim hh D hD
  exact ⟨finElimEq D (Fin σ), inferInstance, pos, size, existsFintype_iff_exists_fintypeZero.2 move⟩

theorem existsFintype_finElim_one_mul (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BoolCube k) {f₁ : G₁ → Equiv.Perm (BoolCube k)}
    {fl : G → Equiv.Perm (BoolCube k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → ExistsImpBoolAdd 𝓕 p j fl β ld)
    (hR : exists2 f₁ (card G) β (ld + 1) lam) : ExistsFintypeZeroIsValid hyp D (finElimCardNamespace G₁ G) 1 (192 * lam + 24) 1 :=
  existsFintype_iff_exists_fintypeZero.2 (fintypeZero_finElim_one_mul D hk port hh hR)

lemma aux34 {e l w} (h : ExistsFintypeZeroIsValid hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, FintypeZeroIsValidImp hyp D c f e := by
  obtain ⟨c, f, move⟩ := existsFintype_iff_exists_fintypeZero.1 h 0
  obtain ⟨C, hC⟩ := move.aux34 hl hw
  exact ⟨C, f, hC⟩

private lemma zero_lt_card_and_mul_card_le (hh : ∀ 𝓕 p j, hyp 𝓕 p j → ExistsExistsBoolAnd 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      ExistsFintypeZeroIsValid hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using ExistsFintypeZeroIsValid.aux37⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', filterLe_eq_gt_add, dimOf_iSup_eq_gt_move_step_eq⟩ := zero_lt_card_and hh D' pos
    refine ⟨D'', inferInstance, pos', filterLe_eq_gt_add.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans dimOf_iSup_eq_gt_move_step_eq (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma mul_le_pow3 {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have existsLam : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact pow_le_pow12 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul existsLam hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma aux508 {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ BoolCube k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have h6 : card (Σ _ : D, Fin r) = card D * r := by simp
  have h8 : card (BoolCube k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [h6]
    nlinarith
  · rw [Fintype.card_prod, h6, h8, Fintype.card_bool]
    linarith

theorem aux121 (hC : ExistsLamLe) : ExistsGeFintype := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have fn230 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG x2 hβ x3 => ?_⟩
  obtain ⟨f₁, existsLam⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ x3
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have h6 : card (finElimCardNamespace (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_finElim_eq_mul, Fintype.card_fin]
    ring
  have h8 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := zero_lt_card_and_mul_card_le (hyp := fun 𝓕 p j => ExistsExistsBoolAnd 𝓕 p j ∧ ExistsImpBoolAdd 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (finElimCardNamespace (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := aux508 pos (mul_le_pow3 (by norm_num) hk x2 (h6 ▸ size))
  have round := (stars.trans (existsFintype_fin_zero_one D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (existsFintype_finElim_one_mul _ fill port (fun _ _ _ => And.right) existsLam) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := aux34 round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end CoreLib.Counting.NSAux
