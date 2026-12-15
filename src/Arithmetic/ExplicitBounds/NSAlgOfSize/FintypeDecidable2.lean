import Arithmetic.ExplicitBounds.NSAlgOfSize.DetDivNotMem

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.LiftSubUnit
open MvPolynomial

namespace FintypeDecidableImpFintypeDecidable

theorem eval₂_aeval_elim_eq {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_aeval_elim_eq {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) =
        aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem detDiv_eq_gt_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    detDivNot_mem T (fun i => map ψ (ρ i)) = map ψ (detDivNot_mem T ρ) := by
  unfold detDivNot_mem
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end FintypeDecidableImpFintypeDecidable

open FintypeDecidableImpFintypeDecidable in
theorem fintypeDecidable25 : FintypeDecidableImpFintypeDecidable := by
  intro h6 x2 hlift K F π ι _ _ _ _ _ z p T ρ x hp x3 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let f3 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have h8 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, Arithmetic2.V.Def.val, hp k]
  have h9 : (fun i => map z.φ (f3 i)) = fun i => NSAndJumpOne.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [f3, map_aeval_elim_eq, h8, NSAndJumpOne.subst]
  have h10 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (f3 i) = aeval x (NSAndJumpOne.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun h9 i, h10]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, f3 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have h11 : detDivNot_mem T f3 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← h10, ← detDiv_eq_gt_map, h9] at h
    exact h6 ι F F T _ x het h
  obtain ⟨q, hq, x4, x5, x6⟩ := x2 ι z.A T f3 P hPprime hmem h11
  obtain ⟨K', _, _, x', z', hloc, hA, hx, x7, hind, hadj⟩ := hlift K F ι z T x q hq x3 x4 x6
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := x7 (f3 i) (x5 i hi)
  rwa [eval₂_aeval_elim_eq] at h

end ExplicitBounds2.NSAlgOfSize.LiftSubUnit
