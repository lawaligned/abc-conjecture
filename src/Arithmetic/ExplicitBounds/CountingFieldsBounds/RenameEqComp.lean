import Arithmetic.V.NSExistsFiniteImp.PrimeImpPadicNormLePadicNorm
import Arithmetic.V.EffectiveForm.LiftPow
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
open MvPolynomial

namespace NSAux27

theorem sub_eq_sub3 {σ R : Type} [Fintype σ] [CommRing R] (e v : σ → R) (p q : MvPolynomial σ ℤ) :
    fn164 e v (p - q) = fn164 e v p - fn164 e v q := by
  simp [fn164, mul_sub, Finset.sum_sub_distrib]

theorem sum_eq_sum6 {σ ι R : Type} [Fintype σ] [Fintype ι] [CommRing R] (e : σ → R) (u : ι → R)
    (v : ι → σ → R)
    (f : MvPolynomial σ ℤ) : fn164 e (∑ a, u a • v a) f = ∑ a, u a * fn164 e (v a) f := by
  simp only [fn164, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem rename_eq_comp {σ τ R : Type} [Fintype σ] [Fintype τ] [CommRing R] {φ : σ → τ}
    (hφ : Function.Injective φ)
    (e v : τ → R) (f : MvPolynomial σ ℤ) : fn164 e v (rename φ f) = fn164 (e ∘ φ) (v ∘ φ) f := by
  classical
  unfold fn164
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨φ, hφ⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [pderiv_rename hφ, aeval_rename]
  · intro i _ hi
    have : i ∉ (rename φ f).vars := by
      intro h
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ f h)
      exact hi (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)
    simp [pderiv_eq_zero_of_notMem_vars this]

theorem aux73 {c B t t' : ℚ} {K : ℕ} (hc : 0 < c) (hK : c * B ≤ K) (ht : |t| ≤ B)
    (ht' : |t'| ≤ B) (h : min (Int.toNat (⌊c * t⌋ + K)) (2 * K) = min
        (Int.toNat (⌊c * t'⌋ + K)) (2 * K)) :
    |t - t'| < 1 / c := by
  have bound : ∀ x : ℚ, |x| ≤ B → -(K : ℤ) ≤ ⌊c * x⌋ ∧ ⌊c * x⌋ ≤ K := by
    intro x hx
    have h1 := abs_le.1 hx
    constructor
    · apply Int.le_floor.2
      push_cast
      nlinarith
    · have : (⌊c * x⌋ : ℚ) ≤ K := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast this
  obtain ⟨a1, a2⟩ := bound t ht
  obtain ⟨mulPowLe2, mulPow2⟩ := bound t' ht'
  have heq : ⌊c * t⌋ = ⌊c * t'⌋ := by omega
  have h3 := Int.abs_sub_lt_one_of_floor_eq_floor heq
  rw [← mul_sub, abs_mul, abs_of_pos hc] at h3
  rw [lt_div_iff₀ hc]
  linarith

end NSAux27

end ExplicitBounds2.CountingFieldsBounds2
