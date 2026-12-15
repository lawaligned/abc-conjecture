import Arithmetic.ExplicitBounds.NSAlgOfSize.DetDivNotMem

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.LiftSubUnit
open MvPolynomial

namespace FieldCharZeroField3

theorem lift_mk'_eq_div {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : Arithmetic2.V.Def K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def algebraMapCompTheorem : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem algebraMap_eq_zero_iff_mem (r : MvPolynomial ι z.A) : algebraMapCompTheorem z q r = 0 ↔ r ∈ q := by
  simp [algebraMapCompTheorem, Ideal.Quotient.eq_zero_iff_mem]

theorem isFractionRing (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem injective_algebraMap_comp {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((algebraMapCompTheorem z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (algebraMap_eq_zero_iff_mem z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((algebraMapCompTheorem z q).comp C))

def liftTheoremEq : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem liftTheorem_eq_algebraMap (a : z.A) : liftTheoremEq z q hC a = algebraMapCompTheorem z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval₂_liftTheorem_comp_subtype (r : MvPolynomial ι z.A) :
    eval₂ ((liftTheoremEq z q hC).comp z.A.subtype) (fun i => algebraMapCompTheorem z q (X i)) r = algebraMapCompTheorem z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [liftTheorem_eq_algebraMap]) fun i => by simp) r

end Field

abbrev kerEval₂HomIsPrime : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (kerEval₂HomIsPrime z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem isUnit_algebraMap (hq : q ≤ kerEval₂HomIsPrime z x) (s : (kerEval₂HomIsPrime z x).primeCompl) :
    IsUnit (algebraMapCompTheorem z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((algebraMap_eq_zero_iff_mem z q _).mp h))

variable (x) in
theorem isUnit_eval₂Hom (s : (kerEval₂HomIsPrime z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def liftVariableDef (hq : q ≤ kerEval₂HomIsPrime z x) : Localization.AtPrime (kerEval₂HomIsPrime z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (isUnit_algebraMap z hq)

variable (x) in
def liftTheoremLe : Localization.AtPrime (kerEval₂HomIsPrime z x) →+* F :=
  IsLocalization.lift (isUnit_eval₂Hom z x)

theorem ker_liftVariable_le_ker (hq : q ≤ kerEval₂HomIsPrime z x) : RingHom.ker (liftVariableDef z hq) ≤
    RingHom.ker (liftTheoremLe z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (kerEval₂HomIsPrime z x).primeCompl l
  rw [RingHom.mem_ker, liftVariableDef, lift_mk'_eq_div, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((algebraMap_eq_zero_iff_mem z q a).mp h))
    · exact absurd h (isUnit_algebraMap z hq s).ne_zero
  rw [RingHom.mem_ker, liftTheoremLe, lift_mk'_eq_div, ha, zero_div]

def eqRangeEq (hq : q ≤ kerEval₂HomIsPrime z x) : Arithmetic2.V.Def (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (liftVariableDef z hq).range
  φ := (Ideal.Quotient.lift _ (liftTheoremLe z x) fun _ h =>
      RingHom.mem_ker.mp (ker_liftVariable_le_ker z hq h)).comp
    (RingHom.quotientKerEquivRange (liftVariableDef z hq)).symm.toRingHom

theorem liftVariable_mem_eqRange (hq : q ≤ kerEval₂HomIsPrime z x) (l : Localization.AtPrime (kerEval₂HomIsPrime z x)) :
    liftVariableDef z hq l ∈ (eqRangeEq z hq).A :=
  ⟨l, rfl⟩

theorem eqRange_liftVariable_eq_liftTheorem (hq : q ≤ kerEval₂HomIsPrime z x) (l : Localization.AtPrime (kerEval₂HomIsPrime z x)) :
    (eqRangeEq z hq).val (liftVariableDef z hq l) = liftTheoremLe z x l := by
  simp only [Arithmetic2.V.Def.val, liftVariable_mem_eqRange z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (liftVariableDef z hq)).symm
      ⟨liftVariableDef z hq l, liftVariable_mem_eqRange z hq l⟩ = Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (liftTheoremLe z x)
      (fun _ h => RingHom.mem_ker.mp (ker_liftVariable_le_ker z hq h))
    ((RingHom.quotientKerEquivRange (liftVariableDef z hq)).symm ⟨liftVariableDef z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem memNe_eqRange (hq : q ≤ kerEval₂HomIsPrime z x) : MemNeZeroImpInv (eqRangeEq z hq) := by
  rintro _ ⟨l, rfl⟩ fn94
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (kerEval₂HomIsPrime z x).primeCompl l
  rw [eqRange_liftVariable_eq_liftTheorem, liftTheoremLe, lift_mk'_eq_div, div_ne_zero_iff] at fn94
  have ha : a ∈ (kerEval₂HomIsPrime z x).primeCompl := fun h => fn94.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [liftVariableDef, lift_mk'_eq_div, inv_div]

end FieldCharZeroField3

open FieldCharZeroField3 in
theorem fieldChar6 : FieldCharZeroField3 := by
  intro K F ι _ _ _ _ _ z T x q hq hK x2 hT
  have := hq
  have := isFractionRing z hK
  have hC := injective_algebraMap_comp hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (liftTheoremEq z q hC).toAlgebra
  have h6 : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => algebraMapCompTheorem z q (X i)) r = algebraMapCompTheorem z q r := eval₂_liftTheorem_comp_subtype z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (liftTheoremEq z q hC).toAlgebra,
    fun i => algebraMapCompTheorem z q (X i), eqRangeEq z x2, memNe_eqRange z x2, fun f hf => ?_,
    fun i => ?_, fun r hr => by rw [h6, algebraMap_eq_zero_iff_mem]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = liftVariableDef z x2
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (kerEval₂HomIsPrime z x)) (C ⟨f, hf⟩)) := by
      rw [liftVariableDef, IsLocalization.lift_eq]
      exact liftTheorem_eq_algebraMap z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨liftVariable_mem_eqRange z x2 _, ?_⟩
    rw [eqRange_liftVariable_eq_liftTheorem, liftTheoremLe, IsLocalization.lift_eq]
    simp [Arithmetic2.V.Def.val, hf]
  · have e : algebraMapCompTheorem z q (X i) = liftVariableDef z x2
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (kerEval₂HomIsPrime z x)) (X i)) := by
      rw [liftVariableDef, IsLocalization.lift_eq]
    change algebraMapCompTheorem z q (X i) ∈ (eqRangeEq z x2).A ∧ (eqRangeEq z x2).val (algebraMapCompTheorem z q (X i)) = x i
    rw [e]
    refine ⟨liftVariable_mem_eqRange z x2 _, ?_⟩
    rw [eqRange_liftVariable_eq_liftTheorem, liftTheoremLe, IsLocalization.lift_eq]
    simp
  · have tower2 : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, liftTheorem_eq_algebraMap,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((algebraMap_eq_zero_iff_mem z q _).mp ?_)
    rw [← hp, ← h6, show (fun t : T => algebraMapCompTheorem z q (X (t : ι))) =
      (fun i => algebraMapCompTheorem z q (X i)) ∘ Subtype.val from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, algebraMapCompTheorem z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => algebraMapCompTheorem z q (X i)) := by
      intro r
      rw [← h6]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end ExplicitBounds2.NSAlgOfSize.LiftSubUnit
