import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldFintypeDefFieldImp
import Arithmetic.ExplicitBounds.NSAlgOfSize.ExtendZeroAdd

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm NS393.Zero4
open Fintype (card)

namespace FieldFintypeImp

theorem le89 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold addPowAdd
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem le_pow7 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le89 hG _)

theorem mul_add_le_addPow (a g : ℕ) : g * (g + g) ≤ addPowAdd a g := by
  unfold addPowAdd
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem mul_add_le3 {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h6 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (le_pow7 h.1 8 g)
  exact (mul_add_le_addPow a g).trans ((h.1.2 g).trans (h6.trans (h.2 g)))

end FieldFintypeImp

open FieldFintypeImp in
theorem fieldFintype6 : FieldFintypeDefFieldImp := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA x2
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, h6, x3⟩ := NSAlgOfSize.NS17.Pred13.ImpFintypeImp2.eq_gt_det_ne_zero2 M
  have he := NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.injective6 M h6
  obtain ⟨l₀, hl₀⟩ := NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.not_mem_range M h6 x2
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.extendZeroAdd e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have h8 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.extendZeroAdd e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.extendZero_eq_extendZero_comp]
    congr 1
    · funext k
      simp only [Function.comp_apply, h8]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, h8]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_add_le3 hS g)
  have h9 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded2 g (N i j)) →
      Bounded2 (G' g) N.det := fun N hN =>
    NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by simpa using hsize) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_card_mul_add_card_det N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have h10 : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.extendZeroAdd, Pi.add_apply, he.extend_apply,
          Pi.single_apply, h10, ↓reduceIte,
          add_zero]
      refine h9 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.extendZeroAdd, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sub (h9 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.extendZeroAdd, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact h6
  · have h := NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumber.sum_mul_extendZero_eq M he l₀ x3 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ExplicitBounds2.NS393.NSFieldAlgebraMv
