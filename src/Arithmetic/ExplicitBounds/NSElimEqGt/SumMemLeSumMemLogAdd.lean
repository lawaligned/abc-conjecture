import Arithmetic.AbcStatement.SharpInequalityAt
import Arithmetic.ExplicitBounds.NSAddCardAdd.FieldNumberFieldFintypeImpPolynomialImports
import Arithmetic.ExplicitBounds.NSDominates.AlgebraMapFieldEqField

noncomputable section
namespace ExplicitBounds2.NS393.NSElimEqGt.NSZeroLtImp
open Arithmetic2 CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Module _root_.AbcStatement2
  Height V V.EffectiveForm
open Fintype (card)

section NSAbsFinEq
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem zero_le10 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem pow_le_mul2 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [AbcStatement2.ht]
  | succ m ih =>
    rw [pow_succ]
    have := NSDominates.FieldCharImpAlgOfSize.mul_le_add (x ^ m) x
    push_cast
    linarith

private theorem sum_mem_le_sum_mem_log_add {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NSDominates.FieldCharImpAlgOfSize.zero_eq_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := NSDominates.FieldCharImpAlgOfSize.add_le_log_add (y a) (∑ i ∈ s, y i)
    linarith

private theorem field_le_mul_one (hQ : Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (x : ι → F) :
    ht (field3 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded2 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (field3 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem field_le_add_one (hQ : Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeLeAndBounded2Coeff g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (field8 c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold field8
  rw [Polynomial.eval₂_eq_sum_range]
  refine (sum_mem_le_sum_mem_log_add _ _).trans ?_
  have x2 := zero_le10 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => zero_le10 _)
        (Finset.sum_nonneg fun l _ => zero_le10 _)
  have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (field3 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := NSDominates.FieldCharImpAlgOfSize.mul_le_add (field3 c x (P.coeff i)) (ϑ ^ i)
        have h2 := field_le_mul_one hQ (hP.2 i) c x
        have h3 := pow_le_mul2 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' x2
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end NSAbsFinEq

def addOneMulOneAdd (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem field_div_field_le {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded2 g D) (hP : NatDegreeLeAndBounded2Coeff g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (tendstoAtTop : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (x2 : ht ϑ ≤ g * J) :
    ht (field8 c x ϑ P / field3 c x D) ≤ addOneMulOneAdd G g * J := by
  have h8 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' h8
  have x3 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have h9 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have x4 := mul_le_mul_of_nonneg_left hA h9
  have hD' := field_le_mul_one hQ hD c x
  have hR := field_le_add_one hQ hP c x ϑ
  have h6 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h10 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left x2 hg0
  have h11 : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (field8 c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left h11 (by positivity))
  calc ht (field8 c x ϑ P / field3 c x D)
        ≤ ht (field8 c x ϑ P) + ht (field3 c x D) :=
        NSDominates.FieldCharImpAlgOfSize.div_le_add _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans x4)
    _ = addOneMulOneAdd G g * J := by unfold addOneMulOneAdd; push_cast; ring

end ExplicitBounds2.NS393.NSElimEqGt.NSZeroLtImp
