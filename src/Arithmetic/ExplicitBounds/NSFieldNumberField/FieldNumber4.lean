import Arithmetic.ExplicitBounds.NSFieldNumberField.MapSubOne
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

section

noncomputable section

namespace ExplicitBounds2.NSFieldNumberField.NSFieldCharZero.FieldNumberImpFieldNumber
open CountingFields2 NumberField Module IsDedekindDomain IntermediateField

theorem permCongr_cycleType_eq_cycleType {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (g : Equiv.Perm α) : (e.permCongr g).cycleType = g.cycleType := by
  have h : e.permCongr g = g.extendDomain
      (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : β => True) fun _ => trivial).symm) := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, Equiv.Perm.cycleType_extendDomain]

instance numberFieldNormalClosureOneAlgebraicClosureInst (K : Subfields2) :
    NumberField (normalClosure ℚ K.1 (AlgebraicClosure ℚ)) := {}

theorem index_eq_mapSub_one (K : Subfields2) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    index K τ = mapSubOne K.1 (τ.restrictNormal (normalClosure ℚ K.1 (AlgebraicClosure ℚ))) := by
  classical
  set L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  let e := normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)
  have h6 : (AlgEquiv.arrowCongr AlgEquiv.refl τ : Equiv.Perm (K.1 →ₐ[ℚ] AlgebraicClosure ℚ)) =
      e.permCongr (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L)) := by
    refine Equiv.ext fun f => AlgHom.ext fun x => ?_
    change τ (f x) = ((τ.restrictNormal L (e.symm f x) : L) : AlgebraicClosure ℚ)
    rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
      IntermediateField.algebraMap_apply]
    rfl
  unfold index mapSubOne
  rw [h6]
  congr 2
  convert permCongr_cycleType_eq_cycleType e (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L))

theorem mem_asIdeal (L : Type) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal := by
  have h6 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime h6.ne_zero).mpr h6
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have h0 : (x : 𝓞 L) = 0 := by simpa using Ideal.mem_comap.mp hx
      rw [Int.cast_eq_zero.mp h0]
      exact zero_mem _)
  have h1 : (p : ℤ) ∈ Q.under ℤ := by
    rw [hQp]
    exact Ideal.mem_span_singleton_self _
  have hmem : (p : 𝓞 L) ∈ Q := by
    have h2 := Ideal.mem_comap.mp h1
    rwa [map_natCast] at h2
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hmem)

end ExplicitBounds2.NSFieldNumberField.NSFieldCharZero.FieldNumberImpFieldNumber

namespace ExplicitBounds2.NSFieldNumberField.NSFieldCharZero
open CountingFields2 NumberField IntermediateField FieldNumberImpFieldNumber

theorem fieldNumber32 : FieldNumberImpFieldNumber := by
  intro eq71 le K p hp hpd
  classical
  let L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  obtain ⟨w, hw⟩ := mem_asIdeal L hp
  have h6 : Nonempty (K.1 →ₐ[ℚ] L) :=
    ⟨(normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)).symm K.1.val⟩
  obtain ⟨σ, hσ, h8⟩ := eq71 K.1 L w p h6 hp hw hpd
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (E := AlgebraicClosure ℚ) σ
  refine ⟨τ, ?_, ?_⟩
  · rw [index_eq_mapSub_one]
    exact h8
  · rw [index_eq_mapSub_one]
    exact le K.1 L w p _ hp hw hσ

end ExplicitBounds2.NSFieldNumberField.NSFieldCharZero
