import Arithmetic.ExplicitBounds.CurveHeights.Value

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

theorem derivative_ne_zero2 [CharZero F] {G : (mvPolynomialFinSection F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : eq52 G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (mvPolynomialFinSection L)
  set φ : mvPolynomialFinSection F →+* mvPolynomialFinSection L := MvPolynomial.map (algebraMap F L)
  have h6 : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : mvPolynomialFinSection F →+* K := (algebraMap (mvPolynomialFinSection L) K).comp φ
  have h8 : Function.Injective ψ := (IsFractionRing.injective (mvPolynomialFinSection L) K).comp h6
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (h8.comp (MvPolynomial.C_injective _ _))
  have h9 : G.map ψ = (lift L G).map (algebraMap (mvPolynomialFinSection L) K) := by
    rw [lift, Polynomial.map_map]
  have h10 : Irreducible (G.map ψ) := by
    rw [h9]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible h10
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective h8 G,
      ← Polynomial.natDegree_map_eq_of_injective h8 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have h11 : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl h11)
  have h14 : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (mvPolynomialFinSection F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (mvPolynomialFinSection F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (mvPolynomialFinSection F)) h14
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
