import Arithmetic.AuxPoly.WdegOneLe

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mapCompField (q : Ideal (Alg K (constDep r n))) :
    Alg K (constDep r n) →+* MvPolynomial (VarT (constDep r n)) (Alg K (constDep r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (field42 p (constDep r n) K).toRingHom

private theorem mem_mapComp_support_iff (q : Ideal (Alg K (constDep r n))) (F : Alg K (constDep r n)) (I : Mon (constDep r n)) :
    I ∈ (mapCompField p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def ExistsMemSupportExistsMem (q : Ideal (Alg K (constDep r n))) (F : Alg K (constDep r n)) : Prop :=
  ∃ I ∈ (mapCompField p K q F).support, ∃ a ∈ F.support, wdeg p 1 I ≤ wdeg p 1 a / p

theorem commRing8 : CommRingImpFactPrime := by
  intro ext p _ K _ r n q R θ hq hR x2 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : VarT (constDep r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * varWt p v
  have hw : ∀ a : Mon (constDep r n), wdeg p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : Alg K (constDep r n), x ≠ 0 → x ∣ R → ExistsMemSupportExistsMem p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h6 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_mapComp_support_iff q _ 0).2 ?_, 0, ?_, by simp [wdeg]⟩
      · have hcop : field42 p (constDep r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (field42 p (constDep r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih x3 x4
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans x4)
      obtain ⟨a₁, ha₁, h8⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans x4)
      unfold WdegOneLe at h8
      push Not at h8
      obtain ⟨I₁, hle₁, hI₁⟩ := h8
      rw [← mem_mapComp_support_iff] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', x5⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : wdeg p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 x2) ha
  have hθ : wdeg p 1 I ≤ θ := by
    calc wdeg p 1 I ≤ wdeg p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_mapComp_support_iff q R I).1 hI (hind I hθ)

end Arithmetic2.AuxPoly
