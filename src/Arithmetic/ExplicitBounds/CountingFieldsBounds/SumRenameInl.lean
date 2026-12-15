import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt
import Arithmetic.V.EffectiveForm.LiftPow

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace MvPolynomialImpLift

theorem bounded2_4 (field133 : MvPolynomialLeImp) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (field133 σ σ g g' P P).1 h hP

def sumRenameInl {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem bounded2_add_one_add (field133 : MvPolynomialLeImp) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, Bounded2 g (x p)) :
    Bounded2 (g + 1 + card σ) (sumRenameInl x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      Bounded2 (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, h6, -⟩ :=
        field133 (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := field133 (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (h6 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    field133 (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem aeval_comp_eq_aeval {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem comp_eq_comp {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    NSCommRingFintype.fn273 (f ∘ z) = f ∘ NSCommRingFintype.fn273 z := by
  funext i
  simp only [NSCommRingFintype.fn273, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem aeval_elim_comp_imp {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem aeval_elim_comp_elim {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ NSCommRingFintype.fn273 z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (sumRenameInl x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [sumRenameInl, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, aeval_comp_eq_aeval]

theorem mul_one_le {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.le119 h₀) (by norm_num)

end MvPolynomialImpLift

open MvPolynomialImpLift in
theorem mvPolynomial21 : NSCommRingFintype.MvPolynomialImpLift := by
  intro field133 G G' hG maps g d σ _ x hd hx
  have hH : Bounded2 (2 * g + 1) (sumRenameInl x) :=
    bounded2_4 field133 (by omega) (bounded2_add_one_add field133 x hx)
  obtain ⟨R, hR, x2⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (sumRenameInl x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, x3, -⟩ :=
      field133 σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact bounded2_4 field133 (mul_one_le hG g) (x3 R hR α)
  · have hy : (Sum.elim X (C ∘ NSCommRingFintype.fn273 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      NSCommRingFintype.fn273 (C ∘ z) := by
      rw [comp_eq_comp]; rfl
    have h := x2 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ NSCommRingFintype.fn273 z)) hy
    rw [aeval_elim_comp_imp] at h
    simp only [aeval_elim_comp_elim] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
