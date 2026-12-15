import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Eval
import Arithmetic.ExplicitBounds.NSLeExpSub.ExistsDerivationEqOne

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D
open scoped IntermediateField.algebraAdjoinAdjoin

section Sec148
variable {R : Type*} [CommRing R]

private def eval₂RingHomZeroOne : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def ofRingHomEval₂HomRingHomComp : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) eval₂RingHomZeroOne
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [eval₂RingHomZeroOne])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [eval₂RingHomZeroOne]
      · fin_cases i <;> simp [eval₂RingHomZeroOne])

private theorem ofRing_eq_eval₂RingHomComp (G : MvPolynomial (Fin 2) R) : ofRingHomEval₂HomRingHomComp G = eval₂RingHomComp G := rfl

end Sec148

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]

private theorem eval₂RingHomComp_eval₂_eq (x y : Ω) (G : MvPolynomial (Fin 2) AlgebraicNumbers2) :
    (eval₂RingHomComp G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [eval₂RingHomComp]
  | add p q hp hq => simp_all [eval₂RingHomComp]
  | mul_X p i hp => fin_cases i <;> simp_all [eval₂RingHomComp]

private theorem isIntegral_algebraicNumbers2_and_finrank (F : MvPolynomial (Fin 2) AlgebraicNumbers2) (x y : Ω) (hx : Transcendental AlgebraicNumbers2 x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral AlgebraicNumbers2⟮x⟯ y ∧ finrank AlgebraicNumbers2⟮x⟯ AlgebraicNumbers2⟮x⟯⟮y⟯ = (eval₂RingHomComp F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin AlgebraicNumbers2 {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental AlgebraicNumbers2 x hx
  let φ := (eval₂RingHomComp F).map (e : AlgebraicNumbers2[X] →+* Algebra.adjoin AlgebraicNumbers2 {x})
  have h9 : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (eval₂RingHomComp F) from rfl, MulEquiv.irreducible_iff,
      ← ofRing_eq_eval₂RingHomComp, MulEquiv.irreducible_iff]
    exact hirr
  have h10 : φ.natDegree = (eval₂RingHomComp F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← eval₂RingHomComp_eval₂_eq] at hF'
  have h6 : (eval₂RingHomComp F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (eval₂RingHomComp F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply ofRingHomEval₂HomRingHomComp.injective
    rw [ofRing_eq_eval₂RingHomComp, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := h9.isPrimitive (by rwa [h10])
  let ψ := φ.map (algebraMap (Algebra.adjoin AlgebraicNumbers2 {x}) AlgebraicNumbers2⟮x⟯)
  have h11 : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := AlgebraicNumbers2⟮x⟯)).1 h9
  have h14 : ψ.natDegree = (eval₂RingHomComp F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ AlgebraicNumbers2⟮x⟯), h10]
  have hcomp : ((algebraMap AlgebraicNumbers2⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin AlgebraicNumbers2 {x}) AlgebraicNumbers2⟮x⟯)).comp
      (e : AlgebraicNumbers2[X] →+* Algebra.adjoin AlgebraicNumbers2 {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have h8 : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral AlgebraicNumbers2⟮x⟯ y := (show IsAlgebraic AlgebraicNumbers2⟮x⟯ y from
      ⟨ψ, h11.ne_zero, h8⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible h11 h8,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 h11.ne_zero)), h14]

theorem and14 (F : MvPolynomial (Fin 2) AlgebraicNumbers2) (x y : Ω) (e : AlgebraicNumbers2) (hx : Transcendental AlgebraicNumbers2 x)
    (hgen : AlgebraicNumbers2⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : Struct21 Ω, C.t = (x - algebraMap AlgebraicNumbers2 Ω e)⁻¹ ∧ C.finrankAlgebraicNumbers2Def = (eval₂RingHomComp F).natDegree := by
  set t := (x - algebraMap AlgebraicNumbers2 Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap AlgebraicNumbers2 Ω e := by simp [t]
  have heq : AlgebraicNumbers2⟮t⟯ = AlgebraicNumbers2⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers2 x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self AlgebraicNumbers2 t)) (IntermediateField.algebraMap_mem _ e)
  have t3 : Transcendental AlgebraicNumbers2 t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, h6⟩ := isIntegral_algebraicNumbers2_and_finrank F x y hx hF hirr
  have htop : AlgebraicNumbers2⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers2), adjoin_simple_adjoin_simple, hgen]
  have f3 : FiniteDimensional AlgebraicNumbers2⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have h9 : finrank AlgebraicNumbers2⟮x⟯ Ω = (eval₂RingHomComp F).natDegree := by rw [← finrank_top', ← htop, h6]
  have hfin : FiniteDimensional AlgebraicNumbers2⟮t⟯ Ω := by rw [heq]; exact f3
  have hrank : finrank AlgebraicNumbers2⟮t⟯ Ω = (eval₂RingHomComp F).natDegree := by rw [heq]; exact h9
  have : NS287.V.Struct69 AlgebraicNumbers2 Ω := ⟨⟨t, t3, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers2 Ω).injective
  have hsep : ExplicitBounds2.NSLeExpSub.TranscendentalAndIsSeparable AlgebraicNumbers2 t := ⟨t3, inferInstance⟩
  exact ⟨⟨t, t3, hfin, ExplicitBounds2.NSLeExpSub.existsDerivationEq AlgebraicNumbers2 t, ExplicitBounds2.NSLeExpSub.existsDerivation_eq_one hsep⟩,
      rfl, hrank⟩

theorem algebraicNumbers2_sub_algebraMap2 (x y a : Ω) (e : AlgebraicNumbers2) (hgen : AlgebraicNumbers2⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ AlgebraicNumbers2⟮x⟯) :
    AlgebraicNumbers2⟮(x - algebraMap AlgebraicNumbers2 Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := AlgebraicNumbers2⟮(x - algebraMap AlgebraicNumbers2 Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap AlgebraicNumbers2 Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have h9 : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem h9) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem map_aeval_toRingHom_separable (C : Struct21 Ω) (p : AlgebraicNumbers2[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (h6 : p.natDegree = C.finrankAlgebraicNumbers2Def)
    (hgen : AlgebraicNumbers2⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers2 Ω).injective
  let f : AlgebraicNumbers2[X] →+* AlgebraicNumbers2⟮C.t⟯ := (aeval (AdjoinSimple.gen AlgebraicNumbers2 C.t)).toRingHom
  have hf : (algebraMap AlgebraicNumbers2⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have h8 : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral AlgebraicNumbers2⟮C.t⟯ y₁ := ⟨p.map f, hq, h8⟩
  have htop : AlgebraicNumbers2⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers2), adjoin_simple_adjoin_simple, hgen]
  have h9 : (p.map f).natDegree = (minpoly AlgebraicNumbers2⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, h6, Struct21.finrankAlgebraicNumbers2Def, ← adjoin.finrank hint, htop, finrank_top']
  have h10 : p.map f = minpoly AlgebraicNumbers2⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ h8) h9.le
  rw [← hf, ← Polynomial.map_map, h10]
  exact (minpoly.irreducible hint).separable.map

end ExplicitBounds2.NSOneAlgebraMap
