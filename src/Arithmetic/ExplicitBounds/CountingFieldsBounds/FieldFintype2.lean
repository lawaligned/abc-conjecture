import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt

section

noncomputable section

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
namespace FieldFintypeDecidableEq
open MvPolynomial TrivSqZeroExt

def exponents {S σ : Type} [Fintype S] (φ : S → σ) : σ →₀ ℕ := ∑ s, Finsupp.single (φ s) 1

theorem prod_mvPolynomial_eq_monomial {S σ R : Type} [Fintype S] [CommSemiring R] (φ : S → σ) :
    (∏ s, X (φ s) : MvPolynomial σ R) = monomial (exponents φ) 1 := by
  rw [exponents, monomial_sum_one]
  rfl

theorem monomial_exponents_prod {S σ R : Type} [Fintype S] [DecidableEq S] [Fintype σ] [CommSemiring R]
    (c : S → σ → R) :
    ∏ s, ∑ p, C (c s p) * X p = ∑ φ : S → σ, monomial (exponents φ) (∏ s, c s (φ s)) := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun s p => C (c s p) * X p),
      Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, prod_mvPolynomial_eq_monomial, C_mul_monomial, mul_one]

theorem sum_monomial_coeff_eq {ι σ R : Type} [Fintype ι] [DecidableEq σ] [CommSemiring R]
    (e : ι → σ →₀ ℕ)
    (g : ι → R) (α : σ →₀ ℕ) :
    (∑ i, monomial (e i) (g i)).coeff α = ∑ i ∈ Finset.univ.filter (fun i => e i = α), g i := by
  rw [coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial]

theorem prod_eq_prod_pow_exponents {S σ R : Type} [Fintype S] [Fintype σ] [CommSemiring R] (T : σ → R)
    (φ : S → σ) : ∏ s, T (φ s) = ∏ i, T i ^ exponents φ i := by
  have h := congrArg (eval T) (prod_mvPolynomial_eq_monomial (R := R) φ)
  rw [map_prod, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (T i)), one_mul] at h
  simpa only [eval_X] using h

theorem prod_mem_eq_prod {ι R : Type} [CommRing R] (t : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ t, f i).fst = ∏ i ∈ t, (f i).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, fst_mul, ih]

theorem mul_inl_eq_mul {R : Type} [CommRing R] (x : DualNumber R) (t : R) :
    (x * inl t).snd = x.snd * t := by
  simp [snd_mul]

theorem prod_inl_dualNumber_pow {σ R : Type} [Fintype σ] [CommRing R] (T : σ → R) (α : σ →₀ ℕ) :
    ∏ i, (inl (T i) : DualNumber R) ^ α i = inl (∏ i, T i ^ α i) := by
  simp only [← inlHom_apply, ← map_pow, ← map_prod]

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype.FieldFintypeDecidableEq

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open MvPolynomial TrivSqZeroExt
open Fintype (card)

theorem fieldFintype5 : NSCommRingFintype.FieldFintypeDecidableEq := by
  intro F S σ _ _ _ _ w B θ Λ a b T M s₀ hT hB hΛ hM x2 x3 h6
  classical
  set Q : MvPolynomial σ (DualNumber F) := ∏ s, ∑ p, C (NSCommRingFintype.aux44 (a s) (b s) p) * X p with hQ
  have hfst : ∀ s p, (NSCommRingFintype.aux44 (a s) (b s) p).fst = a s p := fun s p => by simp [NSCommRingFintype.aux44]
  have hsnd : ∀ s p, (NSCommRingFintype.aux44 (a s) (b s) p).snd = b s p := fun s p => by simp [NSCommRingFintype.aux44]
  have hcoeff : ∀ α, Q.coeff α = ∑ φ ∈ Finset.univ.filter
      (fun φ : S → σ => FieldFintypeDecidableEq.exponents φ = α),
      ∏ s, NSCommRingFintype.aux44 (a s) (b s) (φ s) := fun α => by
    rw [hQ, FieldFintypeDecidableEq.monomial_exponents_prod, FieldFintypeDecidableEq.sum_monomial_coeff_eq]
  set P := ∏ s, M s with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun s _ => hM s
  have h8 : (Finset.univ : Finset (S → σ)).card ≤ B := by
    rw [Finset.card_univ, Fintype.card_fun]
    exact hB
  have h9 : ∀ α, θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i) ≤ P := by
    intro α
    have heq : (Q.coeff α).fst * ∏ i, T i ^ α i =
        ∑ φ ∈ Finset.univ.filter (fun φ : S → σ => FieldFintypeDecidableEq.exponents φ = α), ∏ s, a s
            (φ s) * T (φ s) := by
      rw [hcoeff, fst_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      have h := (Finset.mem_filter.1 hφ).2
      rw [FieldFintypeDecidableEq.prod_mem_eq_prod]
      simp only [hfst]
      rw [← h, ← FieldFintypeDecidableEq.prod_eq_prod_pow_exponents, ← Finset.prod_mul_distrib]
    rw [heq]
    refine hT.sum (S → σ) _ _ P ((Finset.card_filter_le _ _).trans h8) hP0 fun φ _ => ?_
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun s _ => w.nonneg _) fun s _ => x3 s (φ s)
  have hsupp : Q.support.card ≤ B := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image FieldFintypeDecidableEq.exponents) ?_)
      (Finset.card_image_le.trans h8)
    intro α hα
    rw [MvPolynomial.mem_support_iff, hcoeff] at hα
    obtain ⟨φ, hφ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Finset.mem_image.2 ⟨φ, Finset.mem_univ _, (Finset.mem_filter.1 hφ).2⟩
  set V : DualNumber F := eval (fun p => inl (T p)) Q with hV
  have hV1 : V.snd = ∑ α ∈ Q.support, (Q.coeff α).snd * ∏ i, T i ^ α i := by
    rw [hV, eval_eq', snd_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [FieldFintypeDecidableEq.prod_inl_dualNumber_pow, FieldFintypeDecidableEq.mul_inl_eq_mul]
  have hV2 : V.snd = (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, ∑ p, a s p * T p := by
    have hE : V = ∏ s, ∑ p, NSCommRingFintype.aux44 (a s) (b s) p * inl (T p) := by
      simp only [hV, hQ, map_prod, map_sum, map_mul, eval_C, eval_X]
    have h10 : ∀ s, (∑ p, NSCommRingFintype.aux44 (a s) (b s) p * inl (T p)).fst = ∑ p, a s p * T p := fun s => by
      simp only [fst_sum, fst_mul, fst_inl, hfst]
    have h11 : ∀ s, (∑ p, NSCommRingFintype.aux44 (a s) (b s) p * inl (T p)).snd = ∑ p, b s p * T p := fun s => by
      simp only [snd_sum, FieldFintypeDecidableEq.mul_inl_eq_mul, hsnd]
    rw [hE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), snd_mul,
        FieldFintypeDecidableEq.prod_mem_eq_prod]
    simp only [h10, h11, h6, zero_smul, zero_add, op_smul_eq_mul]
  have arg18 : ∀ α ∈ Q.support, w ((Q.coeff α).snd * ∏ i, T i ^ α i) ≤ Λ * P / θ := by
    intro α _
    rw [le_div_iff₀ hT.pos, map_mul]
    calc w (Q.coeff α).snd * w (∏ i, T i ^ α i) * θ
        ≤ Λ * w (Q.coeff α).fst * w (∏ i, T i ^ α i) * θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (x2 α) (w.nonneg _)) hT.pos.le
      _ = Λ * (θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i)) := by rw [map_mul]; ring
      _ ≤ Λ * P := mul_le_mul_of_nonneg_left (h9 α) hΛ
  have hsum : θ * w V.snd ≤ Λ * P / θ := by
    rw [hV1]
    exact hT.sum (σ →₀ ℕ) Q.support _ (Λ * P / θ) hsupp
        (div_nonneg (mul_nonneg hΛ hP0) hT.pos.le) arg18
  rw [hV2, map_mul, map_prod, le_div_iff₀ hT.pos] at hsum
  have e : ∀ x : ℝ, θ ^ 2 * x = θ * x * θ := fun x => by ring
  rw [e]
  exact hsum

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
