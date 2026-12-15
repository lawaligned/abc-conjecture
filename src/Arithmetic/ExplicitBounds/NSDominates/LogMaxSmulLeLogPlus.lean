import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd
import Arithmetic.ExplicitBounds.NSZeroLeOne.FinrankMulDivAdd
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndInfinitePlaceLeExpOneAdd

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open NumberField Module _root_.AbcStatement2

theorem zero_le_logPlus2 (n : ℤ) : 0 ≤ Arithmetic2.logPlus n := Real.log_nonneg (le_max_left _ _)

theorem abs_le_exp_logPlus (n : ℤ) : |(n : ℝ)| ≤ Real.exp (Arithmetic2.logPlus n) := by
  rw [Arithmetic2.logPlus, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem logPlus_le_logPlus2 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : Arithmetic2.logPlus m ≤ Arithmetic2.logPlus n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem logPlus_le_log3 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : Arithmetic2.logPlus n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem logPlus_le {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    Arithmetic2.logPlus n ≤ E := by
  simpa using logPlus_le_log3 (Real.one_le_exp hE) h

theorem logPlus_mul_le_logPlus_add_logPlus (m n : ℤ) : Arithmetic2.logPlus (m * n) ≤ Arithmetic2.logPlus m + Arithmetic2.logPlus n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [Arithmetic2.logPlus, Arithmetic2.logPlus, Arithmetic2.logPlus, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem logPlus_eq_log {w : ℕ} (hw : 1 ≤ w) : Arithmetic2.logPlus (w : ℤ) = Real.log w := by
  rw [Arithmetic2.logPlus, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem one_le_oneAdd2 : 1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem zero_le_logMax3 (x : 𝓞 F) : 0 ≤ Arithmetic2.NSFactPrimeField.logMaxOne x := Real.log_nonneg (le_max_left _ _)

theorem logMax_zero_eq_zero : Arithmetic2.NSFactPrimeField.logMaxOne (0 : 𝓞 F) = 0 := by
  simpa [Arithmetic2.logPlus] using ExplicitBounds2.NSZeroLeOne.logMax_eq_logPlus (F := F) 0

private theorem le_exp_logMax4 (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (Arithmetic2.NSFactPrimeField.logMaxOne x) := by
  rw [Arithmetic2.NSFactPrimeField.logMaxOne, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem le_logMax (x : 𝓞 F) : ht (x : F) ≤ Arithmetic2.NSFactPrimeField.logMaxOne x := by
  have h := ExplicitBounds2.NSZeroLeOne.finrank_mul_div_add F x 1 one_ne_zero
  have h6 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [h6, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    ExplicitBounds2.NSZeroLeOne.logNorm, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (zero_le_logMax3 x)) (le_exp_logMax4 x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem logPlus_norm_eq_logNorm {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic2.logPlus (Algebra.norm ℤ x) = ExplicitBounds2.NSZeroLeOne.logNorm x :=
  ExplicitBounds2.NSZeroLeOne.logPlus_eq_log_abs _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem logPlus_norm_le_finrank_mul_logMax (x : 𝓞 F) : Arithmetic2.logPlus (Algebra.norm ℤ x) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.logMaxOne x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic2.logPlus, logMax_zero_eq_zero]
  · exact logPlus_norm_eq_logNorm hx ▸ (ExplicitBounds2.NSZeroLeOne.zero_le_logNorm_and x hx).2

theorem logPlus_norm_eq_sum_infinitePlace_mult_mul (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic2.logPlus (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [logPlus_norm_eq_logNorm hx, ExplicitBounds2.NSZeroLeOne.sum_infinitePlace_mult_mul_log_eq_logNorm x hx]

theorem logMax_le_iff_infinitePlace_le_exp (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    Arithmetic2.NSFactPrimeField.logMaxOne x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (le_exp_logMax4 x w).trans (Real.exp_le_exp.2 h),
    ExplicitBounds2.NSZeroLeOne.logMax_le6 x hL⟩

theorem logMax_smul_le_logPlus (n : ℤ) (x : 𝓞 F) : Arithmetic2.NSFactPrimeField.logMaxOne (n • x) ≤ Arithmetic2.logPlus n + Arithmetic2.NSFactPrimeField.logMaxOne x := by
  rw [zsmul_eq_mul, ← ExplicitBounds2.NSZeroLeOne.logMax_eq_logPlus (F := F)]
  exact ExplicitBounds2.NSZeroLeOne.logMax_mul_le_logMax_add_logMax _ _

theorem logMax_le_logMax_mul2 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    Arithmetic2.NSFactPrimeField.logMaxOne x ≤ Arithmetic2.NSFactPrimeField.logMaxOne ((w : 𝓞 F) * x) := by
  rw [Arithmetic2.NSFactPrimeField.logMaxOne, Arithmetic2.NSFactPrimeField.logMaxOne]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem logMax_sum_mem_le_add_card {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, Arithmetic2.NSFactPrimeField.logMaxOne (g i) ≤ B) : Arithmetic2.NSFactPrimeField.logMaxOne (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logMax_zero_eq_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (Arithmetic2.NSFactPrimeField.logMaxOne (g a)) (Arithmetic2.NSFactPrimeField.logMaxOne (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [ExplicitBounds2.NSZeroLeOne.logMax_add_le_max_logMax_add_one (g a) (∑ i ∈ s, g i)]

theorem ne_zero_and_infinitePlace2 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (Arithmetic2.NSFactPrimeField.oneAddLog4 F) * t w :=
  ExplicitBounds2.NSZeroLeOne.ne_zero_and_infinitePlace_le_exp_oneAdd I hI t ht hN

def FieldNumberFieldOneLeOneAdd : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧ ∀ x y : 𝓞 F,
  Arithmetic2.NSFactPrimeField.logMaxOne (x * y) ≤ Arithmetic2.NSFactPrimeField.logMaxOne x + Arithmetic2.NSFactPrimeField.logMaxOne y ∧
  Arithmetic2.NSFactPrimeField.logMaxOne (x + y) ≤ max (Arithmetic2.NSFactPrimeField.logMaxOne x) (Arithmetic2.NSFactPrimeField.logMaxOne y) + 1 ∧ Arithmetic2.NSFactPrimeField.logMaxOne (-x) = Arithmetic2.NSFactPrimeField.logMaxOne x ∧
  0 ≤ Arithmetic2.NSFactPrimeField.logMaxOne x ∧
  (y ≠ 0 → Arithmetic2.NSFactPrimeField.logMaxOne x ≤ Arithmetic2.NSFactPrimeField.logMaxOne (x * y) + ((finrank ℚ F : ℝ) - 1) * Arithmetic2.NSFactPrimeField.logMaxOne y) ∧
  ht (x : F) ≤ Arithmetic2.NSFactPrimeField.logMaxOne x ∧ Arithmetic2.logPlus (Algebra.norm ℤ x) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.logMaxOne x ∧
  (x ≠ 0 → Arithmetic2.logPlus (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (Arithmetic2.NSFactPrimeField.logMaxOne x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, Arithmetic2.NSFactPrimeField.logMaxOne (n : 𝓞 F) = Arithmetic2.logPlus n

theorem fieldNumber69 : FieldNumberFieldOneLeOneAdd := fun _ _ _ =>
  ⟨one_le_oneAdd2, fun x y => ⟨ExplicitBounds2.NSZeroLeOne.logMax_mul_le_logMax_add_logMax x y, ExplicitBounds2.NSZeroLeOne.logMax_add_le_max_logMax_add_one x y,
    ExplicitBounds2.NSZeroLeOne.logMax_sub_eq_logMax x, zero_le_logMax3 x, ExplicitBounds2.NSZeroLeOne.logMax_le_logMax_mul x y, le_logMax x,
    logPlus_norm_le_finrank_mul_logMax x, logPlus_norm_eq_sum_infinitePlace_mult_mul x, fun _ hL => logMax_le_iff_infinitePlace_le_exp x hL, ExplicitBounds2.NSZeroLeOne.logMax_eq_logPlus⟩⟩

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
