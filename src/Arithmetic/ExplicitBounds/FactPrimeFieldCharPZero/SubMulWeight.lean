import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinDef

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def eqMulDef {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def subMulWeight {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (NSEq.addOneMul p) b +
    ∑ i, (eqMulDef g i₀ i : ℤ) * Finsupp.weight (NSEq.oneEqPowOne p i) b

def LtZeroImp {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : NSEq.SpaceImpSubmodule K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : NSEq.mvPolynomialFinDef R s m) : Prop :=
  ∀ b, (subMulWeight p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (subMulWeight p g α i₀ x b).toNat

section Holds

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem subMul_add_eq_subMul (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    subMulWeight p g α i₀ (x + y) (b₁ + b₂) = subMulWeight p g α i₀ x b₁ + subMulWeight p g α i₀ y b₂ := by
  simp only [subMulWeight, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem subMul_eq_subMul_add (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    subMulWeight p g α i₀ y b = subMulWeight p g α i₀ x b + (y - x) := by
  simp only [subMulWeight]
  ring

private theorem subMul_zero_fin_imp (x : ℤ) : subMulWeight p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [subMulWeight]

private theorem subMul_single_one_eq (x : ℤ) (v : Fin s × Fin m) :
    subMulWeight p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (eqMulDef g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [subMulWeight, Finsupp.weight_apply, Finsupp.sum_single_index, NSEq.addOneMul,
      NSEq.oneEqPowOne]

end Holds

section Sec136

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : NSEq.SpaceImpSubmodule K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem ltZero_mvPolynomial {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    LtZeroImp p K Φ g α i₀ D (C r : NSEq.mvPolynomialFinDef R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [subMul_zero_fin_imp]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem ltZero_add_mul {x y : ℤ} {P Q : NSEq.mvPolynomialFinDef R s m}
    (hP : LtZeroImp p K Φ g α i₀ x P) (hQ : LtZeroImp p K Φ g α i₀ y Q) :
    LtZeroImp p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (subMulWeight p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (subMulWeight p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [subMul_add_eq_subMul]
    by_cases h₁ : subMulWeight p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : subMulWeight p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end Sec136

def eqCarrierEqAbsLtZero {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : NSEq.SpaceImpSubmodule K R s H) (m g α : ℕ) (i₀ : Fin s) :
    RFiltration (NSEq.mvPolynomialFinDef R s m) where
  F x :=
    { carrier := {Q | LtZeroImp p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show LtZeroImp p K Φ g α i₀ 0 1 by simpa using ltZero_mvPolynomial Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := ltZero_add_mul Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : NSEq.SpaceImpSubmodule K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem mem_eqCarrier_iff_ltZero (x : ℤ) (Q : NSEq.mvPolynomialFinDef R s m) :
    Q ∈ (eqCarrierEqAbsLtZero p K Φ m g α i₀).F x ↔ LtZeroImp p K Φ g α i₀ x Q :=
  Iff.rfl

theorem monotone_eqCarrier2 : Monotone (eqCarrierEqAbsLtZero p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [mem_eqCarrier_iff_ltZero] at hQ ⊢
  intro b
  have e := subMul_eq_subMul_add (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem mvPolynomial_mem_eqCarrier (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : NSEq.mvPolynomialFinDef R s m) ∈ (eqCarrierEqAbsLtZero p K Φ m g α i₀).F D :=
  ltZero_mvPolynomial Φ g α i₀ hr

theorem mvPolynomial_mem_eqCarrier_mul (v : Fin s × Fin m) :
    (X v : NSEq.mvPolynomialFinDef R s m) ∈ (eqCarrierEqAbsLtZero p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - eqMulDef g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [mem_eqCarrier_iff_ltZero]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : subMulWeight p g α i₀
        ((α * ((v.2 : ℕ) + 1) - eqMulDef g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [subMul_single_one_eq]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end ExplicitBounds2.FactPrimeFieldCharPZero
