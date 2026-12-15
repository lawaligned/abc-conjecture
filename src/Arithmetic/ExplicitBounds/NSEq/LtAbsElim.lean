import Arithmetic.ExplicitBounds.NSEq.RingHomAlgebraMap
import Arithmetic.ExplicitBounds.NSEq.FieldNumberFieldFin
import Arithmetic.ExplicitBounds.NSEq.MvPolynomial
import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

namespace ExplicitBounds2.NSEq.FinImpStructAddOne

open MvPolynomial IntermediateField FiniteDimensionalFinImpLe

section Constants

theorem pred_mvPolynomial2 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    Pred11 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (ExplicitBounds2.sumMem_mvPolynomial_eq_natAbs c).trans_le h⟩

theorem natAbs_le_pow {X a : ℕ} {σ : Type} {c : ℤ}
    (h : Pred11 X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (ExplicitBounds2.sumMem_mvPolynomial_eq_natAbs c).symm.trans_le h.2

end Constants

section Sec86

variable (h6 : LeImpRingHomImpLe) {X s : ℕ} (hX : 2 ≤ X)
include h6 hX

private theorem ringHom_add_sum_mem {a : ℕ} (f : ℕ → integralClosureMvPolynomialAlgebraicClosure s) :
    ∀ n : ℕ, (∀ k < n, RingHomOneLe X a (f k)) → RingHomOneLe X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using ringHom_zero_integralClosure hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using ringHom_max_add_one h6 hX
      (ringHom_add_sum_mem f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end Sec86

theorem algebraMap_integralClosure_algebraicClosure_eq2 {s : ℕ} (P : mvPolynomialFinAbbrev s) :
    ((algebraMapMvPolynomialDef P : integralClosureMvPolynomialAlgebraicClosure s) : algebraicClosureFractionRingAbbrev s) =
      algebraMap (fractionRingMvPolynomialAbbrev s) (algebraicClosureFractionRingAbbrev s) (algebraMap (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem eq_pow_mul_eval₂_of_exists_integralClosure (h6 : LeImpRingHomImpLe) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (mvPolynomialFinAbbrev s)) (hq : NatDegreeLeAndPredCoeff X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : integralClosureMvPolynomialAlgebraicClosure s) (hτ : RingHomOneLe X β τ) :
    ∃ z : integralClosureMvPolynomialAlgebraicClosure s, RingHomOneLe X ((n + 1) * β + (n + 1)) z ∧
      (z : algebraicClosureFractionRingAbbrev s) ∈ (fractionRingMvPolynomialAbbrev s)⟮(τ : algebraicClosureFractionRingAbbrev s)⟯ ∧
      ∀ (χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp algebraMapMvPolynomialDef) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), algebraMapMvPolynomialDef (q.coeff k) * (h₀ : integralClosureMvPolynomialAlgebraicClosure s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine ringHom_add_sum_mem h6 hX _ (n + 1) fun k hk => ?_
    refine ringHom h6 hX (ringHom_add_mul h6 hX (ringHom_add_mul h6 hX (ringHom_algebraMap2 h6 hX (hq.2 k))
      (ringHom_mul_pow h6 hX (ringHom_integralClosure h₀ hh) (n - k))) (ringHom_mul_pow h6 hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : mvPolynomialFinAbbrev s) : ((algebraMapMvPolynomialDef P : integralClosureMvPolynomialAlgebraicClosure s) : algebraicClosureFractionRingAbbrev s) ∈ (fractionRingMvPolynomialAbbrev s)⟮(τ : algebraicClosureFractionRingAbbrev s)⟯ := by
      rw [algebraMap_integralClosure_algebraicClosure_eq2]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem le_and_mem_and {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, x2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, x2, by rwa [← Polynomial.aeval_def]⟩
  have h8 : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y x2.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ h8

section Sec10

variable {s r : ℕ} (e : Fin s → ℕ)

def ltAbsElim : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def ltAbsElimConsSingle : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem ltAbs_eq_mul_inl {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (ltAbsElim (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [ltAbsElim, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem ltAbs_eq_mul_inr {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (ltAbsElim (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [ltAbsElim, Matrix.mul_apply, Pi.single_apply]

theorem ltAbs_eq_mul_ltAbs : ltAbsElim (r := r) e * ltAbsElimConsSingle (r := r) e = 1 := by
  ext (i | j) l
  · rw [ltAbs_eq_mul_inl]
    simp [ltAbsElimConsSingle, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [ltAbs_eq_mul_inr]
    cases j using Fin.cases <;> simp [ltAbsElimConsSingle, Matrix.one_apply, Pi.single_apply, eq_comm]

def transFinCongrOmega (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem ltAbs_eq_mul_ltAbs_eq_one : ltAbsElimConsSingle (r := r) e * ltAbsElim (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (transFinCongrOmega s r).symm).mp (ltAbs_eq_mul_ltAbs e)

theorem mul_ltAbs_eq_inl {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * ltAbsElimConsSingle (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [ltAbsElimConsSingle, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem mul_ltAbs_eq_inr {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * ltAbsElimConsSingle (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [ltAbsElimConsSingle, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem mul_ltAbs_eq_inr_succ_eq_inr {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * ltAbsElimConsSingle (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [ltAbsElimConsSingle, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end Sec10

end ExplicitBounds2.NSEq.FinImpStructAddOne
