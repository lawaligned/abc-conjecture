import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MvPolynomialImpFinImpImpAndJump

def fn166 (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem monotone20 : Monotone fn166 := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem le183 (g : ℕ) : g ≤ fn166 g := by
  unfold fn166
  nlinarith

theorem le75 {G : ℕ → ℕ} (hG : And3 G) (b : ℕ) : fn166 b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fn166
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem pow_le_jump2 {G : ℕ → ℕ} (hG : And3 G) {k g : ℕ} (hk : k ≤ g) :
    fn166^[k] g ≤ jump G g := by
  have fn99 : id ≤ G := fun b => le_trans (le183 b) (le75 hG b)
  have h6 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le fn99 99 g)
  calc fn166^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le monotone20 (le75 hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le fn99 h6 g
    _ = jump G g := rfl

theorem fin_prod_cons {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem fin_aeval_elim_comp (field133 : MvPolynomialLeImp) (roots : NSCommRingFintype.FinImpMvPolynomialOptionBounded2) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → Bounded2 g H →
      ∃ R : MvPolynomial τ ℤ, Bounded2 (fn166^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = NSCommRingFintype.fn273 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (field133 (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((field133 (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : Bounded2 (fn166 g) R₁ :=
      (field133 (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, fn94⟩ := ih (fn166 g) d τ u R₁ (by have := le183 g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [fn94 A z y hy, fin_prod_cons]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end MvPolynomialImpFinImpImpAndJump

theorem mvPolynomial20 : NSCommRingFintype.MvPolynomialImpFinImpImpAndJump := by
  intro field133 roots G G' tendstoAtTop g d k τ u H hdk hH
  obtain ⟨R, hR, fn94⟩ := MvPolynomialImpFinImpImpAndJump.fin_aeval_elim_comp field133 roots k g d τ u H hdk hH
  refine ⟨R, (field133 τ τ _ _ R R).1 ?_ hR, fn94⟩
  calc MvPolynomialImpFinImpImpAndJump.fn166^[k] g ≤ jump G g :=
        MvPolynomialImpFinImpImpAndJump.pow_le_jump2 tendstoAtTop.1 (by omega)
    _ ≤ G' g := tendstoAtTop.2 g

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
