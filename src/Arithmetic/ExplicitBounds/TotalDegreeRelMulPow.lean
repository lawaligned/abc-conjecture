import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

section

noncomputable section

namespace ExplicitBounds2

open MvPolynomial
open CoreLib.JetTheory.NSCoprime (ex one_le_and_le_pow)

def TotalDegreeLeAnd {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section Sec20

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def MemMrangeMonomialOneHom (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem memMrange_mvPolynomial_one (x : σ) : MemMrangeMonomialOneHom (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem MemMrangeMonomialOneHom.mono (hf : MemMrangeMonomialOneHom f n) (h : n ≤ n') :
    MemMrangeMonomialOneHom f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem MemMrangeMonomialOneHom.mul (hf : MemMrangeMonomialOneHom f m) (hg : MemMrangeMonomialOneHom g n) :
    MemMrangeMonomialOneHom (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem MemMrangeMonomialOneHom.pow (hf : MemMrangeMonomialOneHom f n) (e : ℕ) :
    MemMrangeMonomialOneHom (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem MemMrangeMonomialOneHom.aux5 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, MemMrangeMonomialOneHom (F i) n) : MemMrangeMonomialOneHom (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem MemMrangeMonomialOneHom.totalDegree_one2 (hf : MemMrangeMonomialOneHom f n) (h : n ≤ n') :
    TotalDegreeLeAnd f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, h6⟩ := hf
  refine ⟨h6.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end Sec20

namespace TotalDegreeLeAnd

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem aux36 (hf : TotalDegreeLeAnd f n c) (hg : TotalDegreeLeAnd g n c') :
    TotalDegreeLeAnd (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : TotalDegreeLeAnd f n c) (hn : n ≤ n') (hc : c ≤ c') :
    TotalDegreeLeAnd f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end TotalDegreeLeAnd

private theorem memMrange_powerOf_pow_add {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    MemMrangeMonomialOneHom (Arithmetic2.NSFactPrimeField.powerOf r v) (r ^ 4 + r ^ 2) := by
  have := MemMrangeMonomialOneHom.aux5 (n := r ^ 2) Finset.univ fun j _ ↦
    ((memMrange_mvPolynomial_one (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j)).pow (ex r j)).mono
      (by simpa using (one_le_and_le_pow hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem memMrange_mul_pow_add {r : ℕ} (hr : 1 ≤ r) :
    MemMrangeMonomialOneHom (Arithmetic2.NSFactPrimeField.mul2 r) (3 * (r ^ 4 + r ^ 2)) := by
  have := MemMrangeMonomialOneHom.aux5 Finset.univ fun v _ ↦
    (MemMrangeMonomialOneHom.aux5 (n := r ^ 2) Finset.univ fun j _ ↦
      ((memMrange_mvPolynomial_one (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (one_le_and_le_pow hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem totalDegree_rel_mul_pow {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    TotalDegreeLeAnd (Arithmetic2.NSFactPrimeField.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := memMrange_powerOf_pow_add (by omega : 1 ≤ r)
  have hX := memMrange_mvPolynomial_one (σ := Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)
  have h6 x := (hX x).totalDegree_one2 (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [Arithmetic2.NSFactPrimeField.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((h6 _).aux36 (((hU 0).mul ((hU 2).mul (hX _))).totalDegree_one2 (by omega))).aux36
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).totalDegree_one2 (by omega))
  · rw [mul_sub]
    exact (h6 _).aux36 ((((hU 1).mul ((hU 2).mul (hX _))).totalDegree_one2 (by omega)).aux36
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).totalDegree_one2 (by omega)))
  · exact ((h6 _).aux36 ((((hX _).pow r).mul (hX _)).totalDegree_one2 (by omega))).mono le_rfl
      (by norm_num)
  · exact ((h6 _).aux36 ((((hX _).pow r).mul (hX _)).totalDegree_one2 (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((h6 _).aux36 (h6 _)).aux36 (h6 _)
  · rw [← sub_sub]
    exact ((h6 _).aux36 (((hX _).mul (hX _)).totalDegree_one2 (by omega))).aux36
      (((hX _).mul (hX _)).totalDegree_one2 (by omega))
  · exact ((h6 _).aux36 ((memMrange_mul_pow_add (by omega)).totalDegree_one2
      (by omega))).mono le_rfl (by norm_num)

end ExplicitBounds2
