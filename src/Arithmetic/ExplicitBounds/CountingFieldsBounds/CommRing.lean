import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt

section

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
namespace CommRingFintypeImp
open MvPolynomial TrivSqZeroExt

theorem aeval_aux_eq_inl {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (NSCommRingFintype.aux44 y v) f = inl (aeval y f) + inr (fn164 y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [fn164]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [fn164, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : fn164 y v (f * X i) = fn164 y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold fn164
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, NSCommRingFintype.aux44] <;> ring

theorem prod_mem_add_mul {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem aux_eq_aux8 {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    NSCommRingFintype.fn273 (NSCommRingFintype.aux44 z β) = NSCommRingFintype.aux44 (NSCommRingFintype.fn273 z) (NSCommRingFintype.fn12 z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with h6
  have he : e * e = 0 := by rw [h6, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (NSCommRingFintype.aux44 z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← prod_mem_add_mul e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : NSCommRingFintype.aux44 z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, h6, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (NSCommRingFintype.aux44 z β a))).coeff i = inl (NSCommRingFintype.fn273 z i) + inr
      (NSCommRingFintype.fn12 z β i)
  rw [key, Polynomial.coeff_add, h6, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [NSCommRingFintype.fn273, NSCommRingFintype.fn12]

end CommRingFintypeImp

theorem commRing18 : NSCommRingFintype.CommRingFintypeImp := fun _ _ =>
  ⟨fun _ _ y v f => CommRingFintypeImp.aeval_aux_eq_inl y v f, fun _ z β => CommRingFintypeImp.aux_eq_aux8 z β⟩

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
