import Arithmetic.ExplicitBounds.NSFieldNumberField.IntegralIsIntegralZero
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace ExplicitBounds2.NSFieldNumberField.Choice
open MvPolynomial Finset

def symmEqGt {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem injective_symmEq_eq (k r : ℕ) : Function.Injective (symmEqGt (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [symmEqGt] at this
  exact Fin.ext this

def piFinsetFinImp (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (symmEqGt f) (c f)

theorem piFinset_le_icc_sub (k r : ℕ) (B : ℤ) : #(piFinsetFinImp k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold piFinsetFinImp
  refine card_image_le.trans ?_
  simp

theorem mem_piFinset3 {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ piFinsetFinImp k r B := by
  classical
  unfold piFinsetFinImp
  refine mem_image.2 ⟨fun f => P.coeff (symmEqGt f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (symmEqGt (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [symmEqGt]
  show ∑ f, monomial (symmEqGt f) (P.coeff (symmEqGt f)) = P
  calc ∑ f, monomial (symmEqGt f) (P.coeff (symmEqGt f))
      = ∑ s ∈ univ.image (symmEqGt (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            injective_symmEq_eq k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end ExplicitBounds2.NSFieldNumberField.Choice
