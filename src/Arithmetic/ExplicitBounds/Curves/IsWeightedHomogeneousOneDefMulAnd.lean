import Arithmetic.ExplicitBounds.AevalFinEq
import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap

noncomputable section
namespace ExplicitBounds2.Curves
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem eval₂Hom_castRingHom_eq_eval₂Hom_castRingHom (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    fn146 K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![fn146 K g, fn146 K h] c :=
  eval₂Hom_castRingHom_eq_eval₂Hom (fn146 K).toRingHom c g h

private def MapIsWeightedHomogeneousOneDef (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map field10 f).IsWeightedHomogeneous (oneDefEqZero a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (oneDefEqZero a) (p * e) ∧
    (eval₂ (WittVector.map C) (eqGtEqZeroEq p K) f).coeff 0 =
      fn146 K (map field10 f) ∧
    (eval₂ (WittVector.map C) (eqGtEqZeroEq p K) f).coeff 1 =
      ∑ j, fn146 K (pderiv j (map field10 f) ^ p) * X (j, 1) + fn146 K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map field10 f) ^ p * X j ^ (p - 1) -
      map field10 f ^ (p - 1) * pderiv j (map field10 f)

private theorem mapIs_zero (e : ℕ) : MapIsWeightedHomogeneousOneDef p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem mapIs_zero2 (c : WittVector p K) : MapIsWeightedHomogeneousOneDef p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [fn146, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, fn146, rename_C]
  rfl

private theorem mapIs_oneDef (i : Fin 3) : MapIsWeightedHomogeneousOneDef p K a (oneDefEqZero a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [eqGtEqZeroEq, fn146], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [eqGtEqZeroEq, fn146, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem MapIsWeightedHomogeneousOneDef.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MapIsWeightedHomogeneousOneDef p K a e g) (hh : MapIsWeightedHomogeneousOneDef p K a e h) :
    MapIsWeightedHomogeneousOneDef p K a e (g + h) := by
  obtain ⟨hg0, C1, h6, hg1, hg2, hg3⟩ := hg
  obtain ⟨oneAddListHeight2_2, x2, h8, h9, x3, x4⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add oneAddListHeight2_2,
    C1 + x2 + eval₂Hom (Int.castRingHom _) ![map field10 g, map field10 h]
      (aevalFinEq p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (h6.add h8).add
      (eval₂Hom_castRingHom_isWeightedHomogeneous_mul (aevalFin_isHomogeneous p) hg0 oneAddListHeight2_2)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h9, map_add, map_add]
  · rw [eval₂_add, add_coeff_one_eq, hg1, h9, hg2, x3, map_add (map field10),
      ← eval₂Hom_castRingHom_eq_eval₂Hom_castRingHom]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map field10), map_add, map_add, hg3, x4, pderiv_eval₂Hom_castRingHom_eq,
      pderiv_zero_aevalFin_eq, pderiv_one_aevalFin_eq]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem MapIsWeightedHomogeneousOneDef.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MapIsWeightedHomogeneousOneDef p K a e₁ g) (hh : MapIsWeightedHomogeneousOneDef p K a e₂ h) :
    MapIsWeightedHomogeneousOneDef p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, h6, hg1, hg2, hg3⟩ := hg
  obtain ⟨oneAddListHeight2_2, x2, h8, h9, x3, x4⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul oneAddListHeight2_2,
    map field10 g ^ p * x2 + map field10 h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have h10 := (hg0.pow p).mul h8
    have h11 := (oneAddListHeight2_2.pow p).mul h6
    rw [smul_eq_mul, ← mul_add] at h10
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at h11
    exact h10.add h11
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h9, map_mul, map_mul]
  · rw [eval₂_mul, mul_coeff_one_eq_coeff, hg1, h9, hg2, x3]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have h14 (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map field10)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, x4, mul_zero, add_zero,
      add_pow_char]
    simp only [h14]
    ring

private theorem MapIsWeightedHomogeneousOneDef.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MapIsWeightedHomogeneousOneDef p K a e g) (n : ℕ) : MapIsWeightedHomogeneousOneDef p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using mapIs_zero2 (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem mapIs_weight_oneDef_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    MapIsWeightedHomogeneousOneDef p K a (Finsupp.weight (oneDefEqZero a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (oneDefEqZero a) m =
      0 + (m 0 * oneDefEqZero a 0 + m 1 * oneDefEqZero a 1 + m 2 * oneDefEqZero a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (mapIs_zero2 c).mul ((((mapIs_oneDef 0).pow _).mul ((mapIs_oneDef 1).pow _)).mul
    ((mapIs_oneDef 2).pow _))

theorem isWeightedHomogeneous_oneDef_mul_and {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (oneDefEqZero a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (oneDefEqZero a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K) f).coeff 0 =
        fn146 K (MvPolynomial.map field10 f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K) f).coeff 1 =
        ∑ j, fn146 K (MvPolynomial.pderiv j (MvPolynomial.map field10 f) ^ p) *
          MvPolynomial.X (j, 1) + fn146 K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map field10 f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map field10 f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map field10 f) := by
  have key : MapIsWeightedHomogeneousOneDef p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => MapIsWeightedHomogeneousOneDef.add) (mapIs_zero e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using mapIs_weight_oneDef_monomial (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end ExplicitBounds2.Curves
