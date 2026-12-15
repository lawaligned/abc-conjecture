import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace ImpFintypeFieldImpMvPolynomial

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def sumMemSupport [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem eval₂_aeval_mvPolynomial_algHom {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem mul_add_mul_one_add_mul_add {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, NSAlgOfSize.NS17.MvPolynomialLeImp.sumAlgEquiv_coeff_eq_coeff_sumElim] at hγ
  have h := NSAlgOfSize.NS17.MvPolynomialLeImp.le_totalDegree2 _ (mem_support_iff.mpr hγ)
      (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem sum_mem_split_support (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs ((split P).coeff β) ≤
        NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (NSAlgOfSize.NS17.MvPolynomialLeImp.sumMem_rename_le_sumMem Sum.swap P)
  unfold NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl
            fun x _ => by rw [split, NSAlgOfSize.NS17.MvPolynomialLeImp.sumAlgEquiv_coeff_eq_coeff_sumElim]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, NSAlgOfSize.NS17.MvPolynomialLeImp.sumAlgEquiv_coeff_eq_coeff_sumElim] at h
        exact mem_support_iff.mpr h

theorem bounded2_add_card_mul_sumMem [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded2 g P) :
    Bounded2 (g + card Ψ * (g * e)) (sumMemSupport g num den P) := by
  have arg18 : ∀ β ∈ (split P).support,
      Bounded2 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ
        (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow (hnd f).1 (β f))
              (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((mul_add_mul_one_add_mul_add hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded2 g ((split P).coeff β) := fun β =>
    NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sumAlgEquiv_coeff
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (arg18 β hβ).1)
  · change NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs _ ≤ _
    calc NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs (sumMemSupport g num den P)
        ≤ ∑ β ∈ (split P).support, NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs ((split P).coeff β) * 2 ^
            (card Ψ * (g * e)) :=
          (NSAlgOfSize.NS17.MvPolynomialLeImp.sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (NSAlgOfSize.NS17.MvPolynomialLeImp.sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans (Nat.mul_le_mul_left _ (arg18 β
                hβ).2))
      _ ≤ NSAlgOfSize.NS17.MvPolynomialLeImp.sumMemSupportCoeffNatAbs P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (sum_mem_split_support P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_sumMem_eq_prod_aeval_pow_mul [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (sumMemSupport g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← eval₂_aeval_mvPolynomial_algHom, eval₂_eq', sumMemSupport, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((mul_add_mul_one_add_mul_add hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end ImpFintypeFieldImpMvPolynomial

open ImpFintypeFieldImpMvPolynomial in
theorem impFintype7 : ImpFintypeFieldImpMvPolynomial := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h6
  choose num den hnum hden x2 hrel using hq
  have hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => x2 f)
  refine ⟨sumMemSupport g num den P, sumMemSupport g num den Q, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hsize
      (bounded2_add_card_mul_sumMem hnd hP),
    NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hsize (bounded2_add_card_mul_sumMem hnd hQ), ?_, ?_⟩
  · rw [aeval_sumMem_eq_prod_aeval_pow_mul w q hrel hQ.1]
    exact mul_ne_zero hD h6
  · rw [aeval_sumMem_eq_prod_aeval_pow_mul w q hrel hQ.1, aeval_sumMem_eq_prod_aeval_pow_mul w q hrel hP.1]
    field_simp

end ExplicitBounds2.NS393.FinFintypeSub
