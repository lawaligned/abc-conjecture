import Arithmetic.DimCount.Statement
import Arithmetic.DimCount.SumConsOfSumEq

open MvPolynomial

noncomputable section
namespace Arithmetic2.DimCount
open CoreLib.JetTheory.Jet

namespace FactPrimeField10

variable {m : ℕ}

def coordOf (l : Fin 2) (j : Fin (m + 1)) : VarT (constDep 2 (m + 1)) := ⟨(l, j), j.2⟩

def coordOfDefSymmEq (b : Mon (constDep 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (coordOf l j)

def symmEqGtConsFin (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : Mon (constDep 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem coordOf_symmEq_zero_eq (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    coordOfDefSymmEq (symmEqGtConsFin c α c' α') 0 = Fin.cons c α := rfl

theorem coordOf_symmEq_one_eq (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    coordOfDefSymmEq (symmEqGtConsFin c α c' α') 1 = Fin.cons c' α' := rfl

theorem coordOf_zero_eq_zero (b : Mon (constDep 2 (m + 1))) :
    coordOfDefSymmEq b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem eq372 {b b' : Mon (constDep 2 (m + 1))} (h : ∀ l, coordOfDefSymmEq b l = coordOfDefSymmEq b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem eq_symmEq_coordOf_zero (b : Mon (constDep 2 (m + 1))) :
    b = symmEqGtConsFin (coordOfDefSymmEq b 0 0) (Fin.tail (coordOfDefSymmEq b 0))
      (coordOfDefSymmEq b 1 0) (Fin.tail (coordOfDefSymmEq b 1)) := by
  refine eq372 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (coordOfDefSymmEq b 0)).symm
  · exact (Fin.cons_self_tail (coordOfDefSymmEq b 1)).symm

theorem symmEq_tail_coordOf_zero (b : Mon (constDep 2 (m + 1))) {c c' : ℕ} (hc : c = coordOfDefSymmEq b 0 0)
    (hc' : c' = coordOfDefSymmEq b 1 0) :
    symmEqGtConsFin c (Fin.tail (coordOfDefSymmEq b 0)) c' (Fin.tail (coordOfDefSymmEq b 1)) = b := by
  subst hc hc'
  exact (eq_symmEq_coordOf_zero b).symm

theorem weight_eq_sum2 {M : Type*} [AddCommMonoid M] (w : VarT (constDep 2 (m + 1)) → M)
    (b : Mon (constDep 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), coordOfDefSymmEq b l j • w (coordOf l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem pdeg_eq_sum_fin (p : ℕ) (b : Mon (constDep 2 (m + 1))) (l : Fin 2) :
    pdeg p b l = ∑ j : Fin (m + 1), coordOfDefSymmEq b l j * p ^ (j : ℕ) := by
  rw [pdeg, weight_eq_sum2]
  fin_cases l <;> simp [coordOf]

theorem pdeg_eq_coordOf_zero (p : ℕ) (b : Mon (constDep 2 (m + 1))) (l : Fin 2) :
    pdeg p b l = coordOfDefSymmEq b l 0 + aux33 p (Fin.tail (coordOfDefSymmEq b l)) := by
  rw [pdeg_eq_sum_fin, Fin.sum_univ_succ, aux33]
  simp [Fin.tail, mul_comm]

theorem pdeg_symmEq_zero_eq (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    pdeg p (symmEqGtConsFin c α c' α') 0 = c + aux33 p α ∧
      pdeg p (symmEqGtConsFin c α c' α') 1 = c' + aux33 p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [pdeg_eq_coordOf_zero, coordOf_symmEq_zero_eq, coordOf_symmEq_one_eq, Fin.cons_zero,
      Fin.tail_cons]

theorem weightVar_eq_tail_coordOf (p : ℕ) (b : Mon (constDep 2 (m + 1))) :
    weightVarTConstDep p m b = fn75 p (Fin.tail (coordOfDefSymmEq b 0)) + fn75 p (Fin.tail (coordOfDefSymmEq b 1)) := by
  rw [weightVarTConstDep, weight_eq_sum2, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [fn75, Fin.tail, coordOf, mul_comm]

theorem weightVar_symmEq_eq_add (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    weightVarTConstDep p m (symmEqGtConsFin c α c' α') = fn75 p α + fn75 p α' := by
  rw [weightVar_eq_tail_coordOf, coordOf_symmEq_zero_eq, coordOf_symmEq_one_eq, Fin.tail_cons,
    Fin.tail_cons]

theorem wdeg_eq (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : Mon (constDep 2 (m + 1))) :
    wdeg p ω b = (ω 0 * pdeg p b 0 + ω 1 * pdeg p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [wdeg, weight_eq_sum2, pdeg_eq_sum_fin, pdeg_eq_sum_fin, Fin.sum_univ_two]
  simp only [varWt, constDep, coordOf, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem add_mul_inner__add {h11 inner_ c s u e0 : ℕ} (hcs : c = h11 + inner_ + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * h11 + (c + u)) : h11 + (e0 + 2) * (inner_ + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomial_eq_smul_monomial (a : Mon dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem sum_eq_gt_monomial {A : Type*} (f : Alg K dep →ₗ[K] Alg K dep) (u : A →₀ K) (g : A → Mon dep)
    (b : Mon dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq_smul_monomial, map_smul, coeff_smul, smul_eq_mul]

theorem aux115 (f : Alg K dep →ₗ[K] Alg K dep) (Q : Alg K dep) {b : Mon dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomial_eq_smul_monomial, map_smul, coeff_smul, smul_eq_mul] at h6
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul h6)⟩

end Linear

private def symmEqOneMul (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : Mon (constDep 2 (m + 1)) :=
  symmEqGtConsFin x.1 x.2.1 (N * p ^ m - x.1 - aux33 p x.2.1 - aux33 p x.2.2) x.2.2

private def symmEqMulPow (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    Mon (constDep 2 (m + 1)) :=
  symmEqGtConsFin (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - aux33 p x.2.2) x.2.2

private def heightFn (p m D i : ℕ) {q : ℕ} (c : Fin q × (Imp7 p m D i ⊕ FinImpFinImpDiv p m D i)) : ℕ :=
  Sum.elim (fun x => fn75 p x.1.2.1 + fn75 p x.1.2.2) (fun x => fn75 p x.1.2.1 + fn75 p x.1.2.2)
    c.2

private def elimEqGtOneMonomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (Imp7 p m D i ⊕ FinImpFinImpDiv p m D i)) (a : AbcVars p m N) : K :=
  Sum.elim
    (fun x => (aux47 p K m (B' c.1) (monomial (symmEqOneMul p N a.1) 1)).coeff (symmEqOneMul p N x.1))
    (fun x => (fn282 p K m (x.1.1.1 + 2) (aux47 p K m (B' c.1)
      (monomial (symmEqOneMul p N a.1) 1))).coeff (symmEqMulPow p D i N x.1)) c.2

private theorem sum_fin_imp_finImp (h8 : LeImpLe5) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (h9 : Holds q m D i N T) :
    ∑' c : Fin q × (Imp7 p m D i ⊕ FinImpFinImpDiv p m D i), div2 p m T ^ heightFn p m D i c <
      ∑' a : AbcVars p m N, div2 p m T ^ (fn75 p a.1.2.1 + fn75 p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (h8 q p m D i N T hq hp hT hm hi h9)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [heightFn, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem heightFn_le_one_add (hframe : FactPrimeField20) (f3 : FactPrimeFieldCharPMon) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (Imp7 p m D i ⊕ FinImpFinImpDiv p m D i)) (a : AbcVars p m N)
    (h : elimEqGtOneMonomial p K m D i N B' c a ≠ 0) :
    heightFn p m D i c ≤ fn75 p a.1.2.1 + fn75 p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [heightFn, Sum.elim_inl, symmEqOneMul, weightVar_symmEq_eq_add] using hx
  · obtain ⟨b, hb, hx⟩ :=
      aux115 (fn282 p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((f3 p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [heightFn, Sum.elim_inr, symmEqOneMul, symmEqMulPow, weightVar_symmEq_eq_add] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def sumEqGtMonomialOne (p N : ℕ) (u : AbcVars p m N →₀ K) : Alg K (constDep 2 (m + 1)) :=
  u.sum fun a t => monomial (symmEqOneMul p N a.1) t

private theorem injective_abcVars_eq_gt :
    Function.Injective fun a : AbcVars p m N => symmEqOneMul p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => coordOfDefSymmEq b 0) h
  have h1 := congrArg (fun b => coordOfDefSymmEq b 1) h
  simp only [symmEqOneMul, coordOf_symmEq_zero_eq, coordOf_symmEq_one_eq, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem sumEq_coeff_symmEq_one (u : AbcVars p m N →₀ K) (a : AbcVars p m N) :
    (sumEqGtMonomialOne p N u).coeff (symmEqOneMul p N a.1) = u a := by
  rw [sumEqGtMonomialOne, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ h6 => by simp [coeff_monomial, injective_abcVars_eq_gt.ne h6]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem sumEq_ne_zero2 {u : AbcVars p m N →₀ K} (hu : u ≠ 0) : sumEqGtMonomialOne p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (sumEq_coeff_symmEq_one u a).symm)

private theorem pdeg_zero_add_pdeg_one_eq_mul {u : AbcVars p m N →₀ K} {b : Mon (constDep 2 (m + 1))}
    (hb : b ∈ (sumEqGtMonomialOne p N u).support) : pdeg p b 0 + pdeg p b 1 = N * p ^ m := by
  rw [mem_support_iff, sumEqGtMonomialOne, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : symmEqOneMul p N a.1 = b := by
    by_contra h6
    exact ha (by simp [coeff_monomial, h6])
  obtain ⟨h0, h1⟩ := pdeg_symmEq_zero_eq p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - aux33 p a.1.2.1 - aux33 p a.1.2.2) a.1.2.2
  rw [symmEqOneMul, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : Alg K (constDep 2 (m + 1))}

private theorem mem_wtEq_one [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, pdeg p b 0 + pdeg p b 1 = N * p ^ m) : Q ∈ wtEq p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine mem_wtEq_dep_iff.2 fun b hb => ?_
  have h : (pdeg p b 0 : ℝ) + pdeg p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [wdeg_eq p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem add_mul_pow_le_pdeg_zero (hiso : ∀ b ∈ Q.support, pdeg p b 0 + pdeg p b 1 = N * p ^ m)
    (h10 : ∀ x : Imp7 p m D i, Q.coeff (symmEqOneMul p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ pdeg p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [pdeg_eq_coordOf_zero] at hlt
  have h0 := h10 ⟨(coordOfDefSymmEq b 0 0, Fin.tail (coordOfDefSymmEq b 0), Fin.tail (coordOfDefSymmEq b 1)), hlt⟩
  have hc' : N * p ^ m - coordOfDefSymmEq b 0 0 - aux33 p (Fin.tail (coordOfDefSymmEq b 0)) -
      aux33 p (Fin.tail (coordOfDefSymmEq b 1)) = coordOfDefSymmEq b 1 0 := by
    rw [pdeg_eq_coordOf_zero, pdeg_eq_coordOf_zero] at hbt
    omega
  rw [symmEqOneMul, symmEq_tail_coordOf_zero b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem mem_wtGE_indWt_zero [Fact p.Prime]
    (h10 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ pdeg p b 0) : Q ∈ wtGE p _ K (indWt {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine mem_wtGE_dep_iff.2 fun b hb => ?_
  rw [wdeg_eq p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [indWt, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast h10 b hb

private theorem memSupport_sub_one_mul (f3 : FactPrimeFieldCharPMon) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, pdeg p b 0 + pdeg p b 1 = N * p ^ m)
    (h10 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ pdeg p b 0)
    (h11 : ∀ x : FinImpFinImpDiv p m D i, (fn282 p K m (x.1.1.1 + 2) Q).coeff (symmEqMulPow p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : MemSupportAdd p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := aux115 (fn282 p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (f3 p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with x2 | x2
  · obtain rfl : e = 1 := by omega
    simpa using (f3 p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ pdeg p a 0 := by
      rw [← add_mul]
      exact h10 a ha
    have hia := hiso a ha
    rw [← coordOf_zero_eq_zero] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, coordOfDefSymmEq b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨pdeg p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [pdeg_eq_coordOf_zero p b 0] at hlt
    have h0 := h11 ⟨((e0, s), Fin.tail (coordOfDefSymmEq b 0), Fin.tail (coordOfDefSymmEq b 1)), add_mul_inner__add hs hlt⟩
    have hb1 := pdeg_eq_coordOf_zero p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - aux33 p (Fin.tail (coordOfDefSymmEq b 1)) =
        coordOfDefSymmEq b 1 0 := by
      omega
    rw [symmEqMulPow, symmEq_tail_coordOf_zero b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end FactPrimeField10

open FactPrimeField10

theorem leImp23 : LeImpImpFactPrime3 := by
  intro h8 hframe f3 p _ K _ _ m q D i N T B' hq hT hm hi h9
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := NSAux32.ne_zero_and_sum_eq_zero (k := K)
    (fun a : AbcVars p m N => fn75 p a.1.2.1 + fn75 p a.1.2.2) (heightFn p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (div_lt_one2 hp.two_le hT)
    (sum_fin_imp_finImp h8 hp.two_le hq hT hm hi h9) (elimEqGtOneMonomial p K m D i N B')
    (heightFn_le_one_add hframe f3 B')
  have hiso : ∀ v, ∀ b ∈ (aux47 p K m (B' v) (sumEqGtMonomialOne p N u)).support,
      pdeg p b 0 + pdeg p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := aux115 (aux47 p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact pdeg_zero_add_pdeg_one_eq_mul ha
  have h10 v := add_mul_pow_le_pdeg_zero (hiso v) fun x =>
    (sum_eq_gt_monomial (aux47 p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨sumEqGtMonomialOne p N u, sumEq_ne_zero2 hu0,
    mem_wtEq_one fun b => pdeg_zero_add_pdeg_one_eq_mul,
    fun v => ⟨mem_wtGE_indWt_zero (h10 v), fun e he => ?_⟩⟩
  refine memSupport_sub_one_mul f3 (hiso v) (h10 v) (fun x => ?_) he
  exact (sum_eq_gt_monomial ((fn282 p K m (x.1.1.1 + 2)).comp (aux47 p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end Arithmetic2.DimCount
