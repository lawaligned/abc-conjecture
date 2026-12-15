import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.SubMulWeight
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.AbsWeightOneEq
import Arithmetic.ExplicitBounds.MonotoneEqAbsEq

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

def smul_add_one_eq_evens_one_smul {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → NSEq.mvPolynomialFinDef R s
    m) (M' : R)
    (N : ℕ) (Q : NSEq.mvPolynomialFinDef R s m) : NSEq.mvPolynomialFinDef R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem pow_eq_mul_pow {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : NSEq.SpaceImpSubmodule K R s H) {M M' : R} {g : ℕ} (h6 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (pow_mem_space_mul Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (pow_mem_space_mul Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, h6, one_pow, mul_one]

private theorem pow_weight_mvPolynomial_eq {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem weight_eq_eq_weight {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem sum_mul_oneEq_eq (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (NSEq.oneEqPowOne p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [NSEq.oneEqPowOne, mul_ite]

private theorem sum_mem_support_mul_add_one_sub (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - eqMulDef g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (NSEq.addOneMul p) b : ℤ) -
        ∑ i, (eqMulDef g i₀ i : ℤ) * (Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ) := by
  simp only [weight_eq_eq_weight, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (eqMulDef g i₀ i : ℤ) * ((b v : ℤ) * (NSEq.oneEqPowOne p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (eqMulDef g i₀ i : ℤ) * (NSEq.oneEqPowOne p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, sum_mul_oneEq_eq p (fun i => (eqMulDef g i₀ i : ℤ)) v]
  simp only [NSEq.addOneMul]
  push_cast
  ring

private theorem ltZero_add_mul_pow {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : NSEq.SpaceImpSubmodule K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        NSEq.mvPolynomialFinDef R s m) (Q : NSEq.mvPolynomialFinDef R s m)
    (h6 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, LtZeroImp p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h8 : ∀ b ∈ Q.support, AbsWeightOneEq p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    LtZeroImp p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (eqMulDef g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (smul_add_one_eq_evens_one_smul i₀ η M' (l * p ^ m) Q) := by
  set Ψ := eqCarrierEqAbsLtZero p K Φ m g α i₀
  let φ : Fin s × Fin m → NSEq.mvPolynomialFinDef R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let fn224 : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - eqMulDef g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have h10 : ∀ v, C (M' ^ NSEq.oneEqPowOne p i₀ v) * φ v ∈ Ψ.F (fn224 v) := by
    intro v
    by_cases fn94 : v.1 = i₀
    · have h := (mem_eqCarrier_iff_ltZero Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, fn224, NSEq.oneEqPowOne, eqMulDef, fn94]
      exact_mod_cast h
    · simpa [φ, fn224, NSEq.oneEqPowOne, fn94] using mvPolynomial_mem_eqCarrier_mul Φ m g α i₀ v
  rw [← mem_eqCarrier_iff_ltZero Φ m, smul_add_one_eq_evens_one_smul, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h9, hwt, -⟩ := h8 b hb
  obtain ⟨U, hU, x2⟩ := pow_eq_mul_pow Φ h6 hM hM' (l * p ^ m)
    (Finsupp.weight (NSEq.oneEqPowOne p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (h9 i₀)).1])
    (by zify; linarith [(abs_le.mp (h9 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ NSEq.oneEqPowOne p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← pow_weight_mvPolynomial_eq (τ := Fin s × Fin m) (NSEq.oneEqPowOne p i₀) M' b, x2, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * fn224 v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (eqMulDef g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [sum_mem_support_mul_add_one_sub p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (NSEq.addOneMul p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (eqMulDef g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (eqMulDef g i₀ i : ℤ) * (Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h9 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact monotone_eqCarrier2 Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (mvPolynomial_mem_eqCarrier Φ m g α i₀ D _ (hD b)) (mvPolynomial_mem_eqCarrier Φ m g α i₀ _ U hU))
    (prod_mem_sum_mem2 Ψ b.support _ _ fun v _ => pow_mem_mul Ψ (h10 v) (b v))

theorem smulAdd_mul_pow_coeff {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : NSEq.SpaceImpSubmodule K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        NSEq.mvPolynomialFinDef R s m) (Q : NSEq.mvPolynomialFinDef R s m)
    (h6 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, LtZeroImp p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h8 : ∀ b ∈ Q.support, AbsWeightOneEq p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    Pred19 (NSEq.addOneMul p) w₀ (smul_add_one_eq_evens_one_smul i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, AbsWeightOneEq p l y w₀ b →
        (smul_add_one_eq_evens_one_smul i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := ltZero_add_mul_pow Φ i₀ η Q h6 hM hM' hη h8 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (eqMulDef g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (eqMulDef g i₀ i : ℤ) * (Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have eqGt5 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (NSEq.addOneMul p) b : ℤ) := by omega
    have h10 : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (NSEq.addOneMul p) b : ℤ) :=
            by gcongr
    simp only [subMulWeight]
    push_cast at h10 ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h9, -, h11⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have h14 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (eqMulDef g i₀ i : ℤ) * (Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ) ≤
        ∑ i, (eqMulDef g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (eqMulDef g i₀ i : ℤ) ≤ 8 * g := by
        unfold eqMulDef; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h9 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ eqMulDef g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (NSEq.addOneMul p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast h11
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (NSEq.addOneMul p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have h15 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have h16 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [subMulWeight]
    push_cast at hsum ⊢
    linarith

end ExplicitBounds2.FactPrimeFieldCharPZero
