import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm Matrix
open Fintype (card)

namespace ImpFintypeImp2

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem aeval_det_eq_map (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem bounded2_updateCol {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded2 g (M i k)) (hb : ∀ i, Bounded2 g (b i)) (i k : ι) :
    Bounded2 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem bounded2_card_mul_add_card_det (hL : MvPolynomialLeImp) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, Bounded2 g (M i k)) :
    Bounded2 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem aux213 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, fn94, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact fn94 (hA v hAv)

theorem det_mul_eq_updateCol (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end ImpFintypeImp2

open ImpFintypeImp2 in
theorem impFintype3 : ImpFintypeImp2 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, bounded2_card_mul_add_card_det hL _ (bounded2_updateCol M b j hM hb),
      bounded2_card_mul_add_card_det hL M hM, ?_, ?_⟩
  · rw [aeval_det_eq_map]
    exact aux213 A hA
  · rw [aeval_det_eq_map, aeval_det_eq_map, Matrix.map_updateCol]
    exact det_mul_eq_updateCol A _ y hA (by rw [hmul]; ext i; exact hy i) j

end ExplicitBounds2.NS393.FinFintypeSub
