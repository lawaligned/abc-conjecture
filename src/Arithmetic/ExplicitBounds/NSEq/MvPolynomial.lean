import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

noncomputable section
namespace ExplicitBounds2.NSEq
open MvPolynomial
variable {σ : Type}

private theorem sumMem_eq_sumMem (P : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs P = ExplicitBounds2.sumMemSupportCoeffNatAbs P := rfl

theorem aeval_monomial_totalDegree_le {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Pred11 X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      sumMemSupportCoeffNatAbs (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [sumMem_eq_sumMem, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (ExplicitBounds2.sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans ?_
    rw [ExplicitBounds2.sumMem_mvPolynomial_eq_natAbs]
    refine Nat.mul_le_mul_left _ ((ExplicitBounds2.sumMem_prod_mem_le_prod_mem_sumMem2 _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (ExplicitBounds2.sumMem_pow_le_sumMem_pow2 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem mvPolynomial6 : MvPolynomialLeImpPredImp := by
  intro σ X a b P P' hX
  have h8 : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right h8 hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (ExplicitBounds2.sumMem_sub_eq_sumMem4 P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc ExplicitBounds2.sumMemSupportCoeffNatAbs (P + P') ≤ X ^ max a b + X ^ max a b :=
          (ExplicitBounds2.sumMem_add_le_sumMem_add_sumMem2 _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right h8 (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right h8 (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (ExplicitBounds2.sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (ExplicitBounds2.sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds2.sumMemSupportCoeffNatAbs (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [ExplicitBounds2.sumMem_monomial_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = sumMemSupportCoeffNatAbs P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (ExplicitBounds2.le_pow18 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((aeval_monomial_totalDegree_le Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (ExplicitBounds2.sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds2.sumMemSupportCoeffNatAbs (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (aeval_monomial_totalDegree_le Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h8 (hm m hm')))
        _ = sumMemSupportCoeffNatAbs P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem pow_le_pow8 {X X' b b' : ℕ} (hX : 1 ≤ X) (h6 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow h6 (hX.trans h6) hb

theorem Pred11.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Pred11 X b P) (hX : 1 ≤ X)
    (h6 : X ≤ X') (hb : b ≤ b') : Pred11 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (pow_le_pow8 hX h6 hb)⟩

theorem NatDegreeLeAndPredCoeff.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeLeAndPredCoeff X b q) (hX : 1 ≤ X) (h6 : X ≤ X') (hb : b ≤ b') : NatDegreeLeAndPredCoeff X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h6 hb⟩

def Struct43.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : Struct43 X b s r a) (hX : 1 ≤ X)
    (h6 : X ≤ X')
    (hb : b ≤ b') : Struct43 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (pow_le_pow8 hX h6 hb),
    fun i j => (S.inv.2.2.2 i j).trans (pow_le_pow8 hX h6 hb)⟩
  scale := S.scale
  scaleNeZero := ⟨S.scaleNeZero.1, S.scaleNeZero.2.trans (pow_le_pow8 hX h6 hb)⟩
  eqn := S.eqn
  eqnMonicAnd := fun i => ⟨(S.eqnMonicAnd i).1, (S.eqnMonicAnd i).2.1.mono hX h6 hb, (S.eqnMonicAnd i).2.2⟩

theorem finImp15 : FinImpStructLeImp :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h6 hb => ⟨S.mono (by omega) h6 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h6 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h6 hκ, he⟩⟩

end ExplicitBounds2.NSEq
