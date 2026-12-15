import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.ElimEqGt
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv.NSAevalElimEq2
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4

def aevalElimEq3 {τ σ F : Type} [CommRing F] (w : τ → F) :
    MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)

theorem subst_eq_aevalElim {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    NSAlgOfSize.NSAndJumpOne.subst w R = aevalElimEq3 w R := rfl

def sumMul {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1

theorem aeval_sumMul_eq_aeval {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (sumMul Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [sumMul, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem aevalElim_sumMul_eq {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ)
    (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : aevalElimEq3 w (sumMul Q p) = Q := by
  have h := aeval_sumMul_eq_aeval (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [aevalElimEq3]
  convert h using 3 <;> exact Subsingleton.elim _ _

theorem totalDegree_add_one_add_sumMul {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    Bounded2 (Q.totalDegree + 1 + Q.support.card) (sumMul Q p) := by
  classical
  have hm : ∀ α : Q.support, Bounded2 Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs _ ≤ _
      rw [NSAlgOfSize.NS17.MvPolynomialLeImp.sumMem_monomial_eq_natAbs]
      simpa using Nat.one_le_two_pow
  have h := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 (σ := τ ⊕ σ) (g := 1 + Q.totalDegree)
      Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ))
        (1 : ℤ))
    (fun α _ => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _) (hm α))
  simpa [sumMul, Finset.card_univ, Fintype.card_coe, add_comm] using h

theorem aevalElim_coeff_eq_aeval {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ)
    (β : σ →₀ ℕ) :
    (aevalElimEq3 w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (aevalElimEq3 w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp
          (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [aevalElimEq3, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this

theorem pderiv_aeval_eq_aeval_pderiv {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ')
    (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]

theorem aeval_totalDegree_le_totalDegree2 {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα

theorem card_le_totalDegree_add {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

def optionEquivLeft2 {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k))
      (Option.map Sum.inr)) R)

theorem natDegree_optionEquiv {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ}
    (hR : Bounded2 g R) :
    NatDegreeLeAndBounded2Coeff g (optionEquivLeft2 R) :=
  NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 hR _)

theorem optionEquiv_map_aevalElim_mvPolynomial {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F)
    (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (optionEquivLeft2 R).map (aevalElimEq3 w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial
      (Fin s) F).toRingHom = optionEquivLeft F (Fin s) (aevalElimEq3 w R) := by
  have h : (Polynomial.mapRingHom (aevalElimEq3 w :
      MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (aevalElimEq3 w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [aevalElimEq3, optionEquivLeft_X_none, optionEquivLeft_X_some,
        optionEquivLeft_C]
  exact RingHom.congr_fun h R

end ExplicitBounds2.NS393.NSFieldAlgebraMv.NSAevalElimEq2

namespace ExplicitBounds2.NS393.NSFieldAlgebraMv.NSAevalElimEq2
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4

theorem field_algebraMap_comp_eq {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K) :
    field3 (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (aevalElimEq3 c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [field3])
      (fun i => by rcases i with k | i <;> simp [field3, aevalElimEq3])

theorem optionEquivLeft_fin_eval₂_aeval_toRingHom_eq {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}
    (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y =
        aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp
      (optionEquivLeft F (Fin s)).toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q

def rescaleBy {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k

theorem rescaleBy_coeff_eq_coeff_pow {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (rescaleBy ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [rescaleBy, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem rescaleBy_natDegree_le {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (rescaleBy ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem rescaleBy_eval₂_mul_eq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ)
    (q : Polynomial R)
    (y : S) : (rescaleBy ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1),
        f (q.coeff k) * y ^ k := by
  rw [rescaleBy, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring

theorem natDegree_add_mul_rescaleBy {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ}
    {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeLeAndBounded2Coeff m q) (hℓ : Bounded2 m ℓ) : NatDegreeLeAndBounded2Coeff (D + m + D * m) (rescaleBy ℓ D q) := by
  refine ⟨(rescaleBy_natDegree_le ℓ D q).trans (by omega), fun k => ?_⟩
  rw [rescaleBy_coeff_eq_coeff_pow]
  split_ifs with hk
  · refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_ (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul
      (hq.2 k) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _

theorem natDegree_add_one_pow {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : NatDegreeLeAndBounded2Coeff m p)
    (hd : d ≤ m) : NatDegreeLeAndBounded2Coeff (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 ?_ (hp.2 k)
  split_ifs
  · simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (σ := σ) (g := m) (m := 1)
      (by simpa using Nat.one_le_two_pow)
  · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial m

theorem degreeLt_algebraMap_comp_field {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K)
    (k1 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ)
    (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : aevalElimEq3 c' ℓ ≠ 0)
    (h6 : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom k1 = 0 → b = 0) :
    ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree (algebraMap F K ∘ c') t (field3 (algebraMap F K ∘ c') t ℓ * k1)
        W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := field_algebraMap_comp_eq c' t
  have h8 : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (aevalElimEq3 c').toRingHom).comp
      (Polynomial.C (aevalElimEq3 c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (aevalElimEq3 c' ℓ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (aevalElimEq3 c').toRingHom).natDegree ≤ a.natDegree :=
        Polynomial.natDegree_map_le
    calc (a.map (aevalElimEq3 c').toRingHom).natDegree *
          (Polynomial.C (aevalElimEq3 c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using h8
  have x2 : ((a.map (aevalElimEq3 c').toRingHom).comp
      (Polynomial.C (aevalElimEq3 c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom k1 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (aevalElimEq3 c' ℓ) = field3 (algebraMap F K ∘ c') t ℓ := by
      rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (h6 _ hb x2) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((aevalElimEq3 c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ

end ExplicitBounds2.NS393.NSFieldAlgebraMv.NSAevalElimEq2

namespace ExplicitBounds2.NS393.NSFieldAlgebraMv.NSAevalElimEq2
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4

theorem pderiv_aevalElim_eq_aevalElim {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (aevalElimEq3 w R) =
        aevalElimEq3 w (pderiv (Sum.inr i) R) := by
  classical
  refine pderiv_aeval_eq_aeval_pderiv _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]

def aevalElimEq {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k))
      (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))

def aevalElimEq2 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)

theorem aevalElim_eq_aevalElim {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    aevalElimEq3 w (aevalElimEq μ R) = aevalElimEq2 μ (aevalElimEq3 w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [aevalElimEq3, aevalElimEq, aevalElimEq2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [aevalElimEq3, aevalElimEq, aevalElimEq2]

theorem aevalElim_totalDegree_le_totalDegree {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (aevalElimEq2 μ R).totalDegree ≤ R.totalDegree :=
  aeval_totalDegree_le_totalDegree2 _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R

theorem pderiv_none_aevalElim_eq {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (aevalElimEq2 μ R) = aevalElimEq2 μ (pderiv (Sum.inr none) R) := by
  classical
  refine pderiv_aeval_eq_aeval_pderiv _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]

theorem totalDegree_le_totalDegree {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0)
    (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega

theorem natDegree6 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeLeAndBounded2Coeff g q)
    (hg : g ≤ g') : NatDegreeLeAndBounded2Coeff g' q :=
  ⟨h.1.trans hg, fun k => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hg (h.2 k)⟩

theorem bounded2_one_mvPolynomial2 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

end ExplicitBounds2.NS393.NSFieldAlgebraMv.NSAevalElimEq2
