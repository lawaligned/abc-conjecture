import Arithmetic.V.EffectiveForm.AlgOfSize

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.NS17
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm MvPolynomial

namespace MvPolynomialLeImp

variable {σ τ : Type}

def sumMemSupportCoeffNatAbs (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem sumMem_eq_sum_mem_coeff_natAbs2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    sumMemSupportCoeffNatAbs P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold sumMemSupportCoeffNatAbs
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem sumMem_zero_mvPolynomial_eq_zero : sumMemSupportCoeffNatAbs (0 : MvPolynomial σ ℤ) = 0 := by
  simp [sumMemSupportCoeffNatAbs]

theorem sumMem_sub_eq_sumMem4 (P : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (-P) = sumMemSupportCoeffNatAbs P := by
  simp [sumMemSupportCoeffNatAbs, support_neg, Int.natAbs_neg]

theorem sumMem_add_le_sumMem_add_sumMem2 (P Q : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (P + Q) ≤ sumMemSupportCoeffNatAbs P + sumMemSupportCoeffNatAbs Q := by
  classical
  rw [sumMem_eq_sum_mem_coeff_natAbs2 (P + Q) (P.support ∪ Q.support) support_add,
    sumMem_eq_sum_mem_coeff_natAbs2 P (P.support ∪ Q.support) Finset.subset_union_left,
    sumMem_eq_sum_mem_coeff_natAbs2 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sumMem_sum_mem_le_sum_mem_sumMem2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupportCoeffNatAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumMem_zero_mvPolynomial_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sumMem_add_le_sumMem_add_sumMem2 _ _).trans (Nat.add_le_add_left ih _)

theorem sumMem_monomial_eq_natAbs (m : σ →₀ ℕ) (c : ℤ) : sumMemSupportCoeffNatAbs (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sumMem_zero_mvPolynomial_eq_zero]
  · simp [sumMemSupportCoeffNatAbs, support_monomial, hc]

theorem sumMem_mul_le_sumMem_mul_sumMem3 (P Q : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (P * Q) ≤ sumMemSupportCoeffNatAbs P * sumMemSupportCoeffNatAbs Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
  unfold sumMemSupportCoeffNatAbs
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, sumMem_monomial_eq_natAbs, Int.natAbs_mul]

theorem sumMem_one_mvPolynomial_eq_one : sumMemSupportCoeffNatAbs (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', sumMem_monomial_eq_natAbs]
  rfl

theorem sumMem_prod_mem_le_prod_mem_sumMem2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sumMemSupportCoeffNatAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumMem_one_mvPolynomial_eq_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem sumMem_pow_le_sumMem_pow2 (P : MvPolynomial σ ℤ) (n : ℕ) : sumMemSupportCoeffNatAbs (P ^ n) ≤ sumMemSupportCoeffNatAbs P ^ n := by
  simpa using sumMem_prod_mem_le_prod_mem_sumMem2 (Finset.range n) fun _ => P

theorem sumMem_rename_le_sumMem (f : σ → τ) (P : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (rename f P) ≤ sumMemSupportCoeffNatAbs P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, sumMem_monomial_eq_natAbs]

theorem le_totalDegree2 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem pderiv_totalDegree_le_totalDegree (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem sumMem_pderiv_le_totalDegree_mul_sumMem (P : MvPolynomial σ ℤ) (i : σ) :
    sumMemSupportCoeffNatAbs (pderiv i P) ≤ P.totalDegree * sumMemSupportCoeffNatAbs P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, sumMem_monomial_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (le_totalDegree2 P ha i)

theorem sum_le7 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc sumMemSupportCoeffNatAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupportCoeffNatAbs (f i) := sumMem_sum_mem_le_sum_mem_sumMem2 _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]

theorem bounded2_4 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded2_zero_mvPolynomial (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem bounded2_one_mvPolynomial (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change sumMemSupportCoeffNatAbs (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, sumMem_monomial_eq_natAbs]
  norm_num

theorem bounded2_mvPolynomial2 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change sumMemSupportCoeffNatAbs (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, sumMem_monomial_eq_natAbs]

theorem bounded2_sub {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (sumMem_sub_eq_sumMem4 P).le.trans hP.2⟩

theorem bounded2_add_one_add2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc sumMemSupportCoeffNatAbs (P + Q) ≤ sumMemSupportCoeffNatAbs P + sumMemSupportCoeffNatAbs Q := sumMem_add_le_sumMem_add_sumMem2 _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring

theorem bounded2_add_mul {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem bounded2_mul_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc sumMemSupportCoeffNatAbs (P ^ k) ≤ sumMemSupportCoeffNatAbs P ^ k := sumMem_pow_le_sumMem_pow2 _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]

theorem bounded2_mul_pderiv2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  refine ⟨(pderiv_totalDegree_le_totalDegree P i).trans (hP.1.trans (by omega)), ?_⟩
  calc sumMemSupportCoeffNatAbs (pderiv i P) ≤ P.totalDegree * sumMemSupportCoeffNatAbs P := sumMem_pderiv_le_totalDegree_mul_sumMem P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring

theorem bounded2_rename2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (sumMem_rename_le_sumMem f P).trans hP.2⟩

theorem bounded2_add_sum_mem2 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := sum_le7 s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring

theorem bounded2_mem_prod_mem {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact bounded2_add_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coeff_mul_prod_mem {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, Bounded2 b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      sumMemSupportCoeffNatAbs (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree :=
            totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc sumMemSupportCoeffNatAbs (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ sumMemSupportCoeffNatAbs (C (P.coeff d)) * sumMemSupportCoeffNatAbs (∏ i ∈ d.support, Q i ^ d i) := sumMem_mul_le_sumMem_mul_sumMem3 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, sumMem_monomial_eq_natAbs]
        refine Nat.mul_le_mul_left _ ((sumMem_prod_mem_le_prod_mem_sumMem2 _ _).trans
            (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (sumMem_pow_le_sumMem_pow2 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left _ hsum))

theorem bounded2_add_mul_aeval {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Bounded2 g' (Q i)) : Bounded2 (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (coeff_mul_prod_mem P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc sumMemSupportCoeffNatAbs (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans (Finset.sum_le_sum fun d hd => (coeff_mul_prod_mem P hP.1 Q hQ hd).2)
      _ = sumMemSupportCoeffNatAbs P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

theorem bounded2_smul {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (u : ℤˣ) :
    Bounded2 g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using bounded2_sub hP

theorem bounded2_card_mul_add_card_det {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded2 g (M i j)) : Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have arg18 : ∀ p : Equiv.Perm τ, Bounded2 (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    bounded2_smul (bounded2_mem_prod_mem Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := sum_le7 Finset.univ _ fun p (_ : p ∈ Finset.univ) => arg18 p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have h6 : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ h6
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf

theorem bounded2 {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : Bounded2 g P) : Bounded2 g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs :=
        (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

theorem sumAlgEquiv_monomial_eq_monomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]

theorem sumAlgEquiv_coeff_eq_coeff_sumElim (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [sumAlgEquiv_monomial_eq_monomial, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

theorem bounded2_sumAlgEquiv_coeff {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : Bounded2 g R)
    (a : σ →₀ ℕ) :
    Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine bounded2 (Finsupp.sumElim a) (fun b b' h => ?_) (sumAlgEquiv_coeff_eq_coeff_sumElim R a)
      (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem natDegree_optionEquivLeft3 {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R) :
    NatDegreeLeAndBounded2Coeff g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1),
      fun k => ?_⟩
  refine bounded2 (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem eq_sum_mem_range (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl

theorem bounded2_mul_add_one {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : NatDegreeLeAndBounded2Coeff g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [eq_sum_mem_range R]
  have arg18 : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        sumMemSupportCoeffNatAbs (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := bounded2_rename2 (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, sumMem_monomial_eq_natAbs, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := sum_le7 _ _ arg18
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

end MvPolynomialLeImp

end ExplicitBounds2.NSAlgOfSize.NS17
