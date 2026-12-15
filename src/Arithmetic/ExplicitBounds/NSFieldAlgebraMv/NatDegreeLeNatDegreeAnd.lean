import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldFintypeDefFieldImp
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4

namespace FieldImpPolynomial

variable {σ : Type}

theorem bounded2_one_mvPolynomial2 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

theorem bounded2_mul2 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hz : z = 0 ∨ z = 1) :
    Bounded2 g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial (σ := σ) g
  · simpa using hP

theorem bounded2_sylvester {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, Bounded2 g (f.coeff k))
    (hh : ∀ k, Bounded2 g (h.coeff k)) (i j : Fin (m + n)) : Bounded2 g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial g

theorem bounded2_card_mul_add {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded2 g (M i j)) (i j : τ) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_card_mul_add_card_det _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact bounded2_one_mvPolynomial2 g
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem natDegree_ne_zero {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h6 : field8 c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at h6
  simp [field8] at h6

theorem resultant2 {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h6 : field8 c t ϑ W = 0) (d4 : ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree c t ϑ W)
    (hb : field8 c t ϑ b ≠ 0) :
    field3 c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := field3 c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have h8 : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, x2, fn94⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', fn94]
    rfl
  have m2 : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have h9 := congrArg (fun p => (p.map s).eval ϑ) m2
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, h8, eval_add, eval_mul,
    eval_map, Polynomial.map_zero, eval_zero] at h9
  have h10 : W.eval₂ φ ϑ = 0 := h6
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [h10, zero_mul, zero_add] at h9
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 h9).resolve_left hb'
  obtain ⟨a, ha, struct3⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have h11 : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [struct3]
    exact h1
  have h14 : field8 c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← h8, ← Polynomial.map_map, ha]
    exact hr
  have h15 : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (d4 a h11 h14 k).trans (ZeroMemClass.coe_zero _).symm
  have h16 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [h15, mul_zero, add_zero] at m2
    exact ((hW.map φ').mul_right_eq_zero_iff).1 m2
  apply x2
  have h17 : Y = 0 := Prod.ext (Subtype.ext h15) (Subtype.ext h16)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, h17, map_zero]

theorem natDegree_le_natDegree_and {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, Bounded2 g (W.coeff k)) (hb : ∀ k, Bounded2 g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, Bounded2 ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, Bounded2 ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using bounded2_card_mul_add _ (bounded2_sylvester (m := N) (n := n) hW hb) i j
  have h8 : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, Bounded2 ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 Finset.univ _
          fun i _ => bounded2_mul2 (hA j i) (h8 i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
        (R := MvPolynomial σ ℤ) N n i, degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 Finset.univ _
      fun j _ => bounded2_mul2 (hx j) (hz j)

theorem add_pow_le5 {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have h8 : (g + 2) ^ 3 ≤ addPowAdd a g := by
    unfold addPowAdd
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold addPowAdd
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have EqOneAndEqOne : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h9 : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (EqOneAndEqOne 8)
  exact h8.trans ((h.1.2 g).trans (h9.trans (h.2 g)))

end FieldImpPolynomial

open FieldImpPolynomial in
theorem fieldImp : FieldImp := by
  intro a G G' x2 g K γ ι _ c t ϑ W b hW h8 hbg h6 d4 hb
  have hN := natDegree_ne_zero hW h6
  obtain ⟨p, r, hr, hrc, fn99⟩ := natDegree_le_natDegree_and hN h8.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := h8.1
    have := hbg.1
    omega
  have x3 := add_pow_le5 x2 g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ x3
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_,
      fun k => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hsize (hrc k)⟩,
    FieldImpPolynomial.resultant2 hW h6 d4 hb, ?_⟩
  · refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (le_trans
      (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_card_mul_add_card_det _ (bounded2_sylvester (m :=
        W.natDegree)
        (n := b.natDegree) h8.2 hbg.2)
  · have := h8.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (field3 c t) ϑ) fn99
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold field8 at h6 ⊢
    rw [h6, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end ExplicitBounds2.NS393.NSFieldAlgebraMv
