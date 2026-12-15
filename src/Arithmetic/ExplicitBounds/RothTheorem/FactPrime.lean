import Arithmetic.ExplicitBounds.RothTheorem.AbsWdegOneEqDef

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def powOneDefRFiltrationAlg (v : VarT (defMapAlgebraFact n)) : ℤ := (p : ℤ) ^ v.1.2

def eqWeightedHomogeneousSubmoduleFbar : NSAux32.RFiltration (Alg (ModP.Fbar p) (defMapAlgebraFact n)) where
  F N := (weightedHomogeneousSubmodule (ModP.Fbar p) (powOneDefRFiltrationAlg p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (powOneDefRFiltrationAlg p n) (1 : Alg (ModP.Fbar p) (defMapAlgebraFact n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem mem_eqWeighted_iff_isWeightedHomogeneous_powOne {P : Alg (ModP.Fbar p) (defMapAlgebraFact n)} {N : ℤ} :
    P ∈ (eqWeightedHomogeneousSubmoduleFbar p n).F N ↔ IsWeightedHomogeneous (powOneDefRFiltrationAlg p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem wdeg_one_eq_weight (a : Mon (defMapAlgebraFact n)) :
    wdeg p 1 a = (Finsupp.weight (powOneDefRFiltrationAlg p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [wdeg, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [varWt, powOneDefRFiltrationAlg, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, defMapAlgebraFact]
  ring

theorem mem_wtEq_defMap_fbar {P : Alg (ModP.Fbar p) (defMapAlgebraFact n)} {N : ℤ}
    (hP : P ∈ (eqWeightedHomogeneousSubmoduleFbar p n).F N) :
    P ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (ModP.Fbar p) {a | wdeg p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show wdeg p 1 a = _
  rw [wdeg_one_eq_weight, (mem_eqWeighted_iff_isWeightedHomogeneous_powOne p n).1 hP (mem_support_iff.1 ha)]

theorem algebraMap_fbar_alg_fbar (c : ModP.Fbar p) :
    algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) c ∈ (eqWeightedHomogeneousSubmoduleFbar p n).F 0 := by
  rw [mem_eqWeighted_iff_isWeightedHomogeneous_powOne, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem leCoeff_eqWeighted_one_genPt (l : Fin 2) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleFbar p n) 1 m (genPt p (defMapAlgebraFact n) (ModP.Fbar p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (genPt p (defMapAlgebraFact n) (ModP.Fbar p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [genPt, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (mem_eqWeighted_iff_isWeightedHomogeneous_powOne p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (genPt p (defMapAlgebraFact n) (ModP.Fbar p) l).coeff j = 0 := by
      simp only [genPt, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def aevalEqGtActOnGenPt (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) :
    Alg (ModP.Fbar p) (defMapAlgebraFact n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar p) (defMapAlgebraFact n) :=
  aeval fun v => (NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) v.1.1).coeff v.1.2

variable {p n}

theorem aevalEq_eq_actOn_genPt (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p)))
    (v : VarT (defMapAlgebraFact n)) :
    aevalEqGtActOnGenPt p n B (X v) = (NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) v.1.1).coeff v.1.2 := by
  rw [aevalEqGtActOnGenPt, aeval_X]

theorem genPt_fbar_coeff_eq (l : Fin 2) {j : ℕ} (h : j < n) :
    (genPt p (defMapAlgebraFact n) (ModP.Fbar p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [genPt, WittVector.coeff_mk]; exact dif_pos h

theorem aevalEq_comp_aevalEq_eq (B C : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) :
    (aevalEqGtActOnGenPt p n B).comp (aevalEqGtActOnGenPt p n C) = aevalEqGtActOnGenPt p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, aevalEq_eq_actOn_genPt, aevalEq_eq_actOn_genPt, ← NSAux32.actOn_eq_actOn_mul]
  have h6 : aevalEqGtActOnGenPt p n B ((NSAux32.actOn C (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (aevalEqGtActOnGenPt p n B : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (ModP.Fbar p) (defMapAlgebraFact n))
        (NSAux32.actOn C (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [h6, NSAux32.map_ringHom_actOn_eq]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (aevalEqGtActOnGenPt p n B : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (ModP.Fbar p) (defMapAlgebraFact n))
        (genPt p (defMapAlgebraFact n) (ModP.Fbar p) i)) =
      WittVector.truncate n (NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        genPt_fbar_coeff_eq i j.2]
    exact aevalEq_eq_actOn_genPt B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (NSAux32.truncate_actOn_eq_truncate C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem aevalEq_one_matrix_fin : aevalEqGtActOnGenPt p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) =
    AlgHom.id (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [aevalEq_eq_actOn_genPt, NSAux32.actOn_one_matrix_eq2, AlgHom.id_apply, genPt_fbar_coeff_eq v.1.1 v.2]
  rfl

theorem injective_aevalEq {B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))}
    (hB : IsUnit B.det) :
    Function.Injective (aevalEqGtActOnGenPt p n B) := by
  have h : (aevalEqGtActOnGenPt p n B⁻¹).comp (aevalEqGtActOnGenPt p n B) =
      AlgHom.id (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) := by
    rw [aevalEq_comp_aevalEq_eq, Matrix.mul_nonsing_inv _ hB, aevalEq_one_matrix_fin]
  exact Function.LeftInverse.injective (g := aevalEqGtActOnGenPt p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem actOn_genPt_defMap_fbar (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p)))
    (v : VarT (defMapAlgebraFact n)) :
    (NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) v.1.1).coeff v.1.2 ∈
      (eqWeightedHomogeneousSubmoduleFbar p n).F (powOneDefRFiltrationAlg p n v) := by
  have h := NSAux32.LeCoeffMemMulPow.actOn (algebraMap_fbar_alg_fbar p n) B
    (fun i => leCoeff_eqWeighted_one_genPt p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem isWeightedHomogeneous_powOne_aevalEq_monomial
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p)))
    (a : Mon (defMapAlgebraFact n)) (c : ModP.Fbar p) :
    IsWeightedHomogeneous (powOneDefRFiltrationAlg p n) (aevalEqGtActOnGenPt p n B (monomial a c))
      (Finsupp.weight (powOneDefRFiltrationAlg p n) a) := by
  have x2 := IsWeightedHomogeneous.prod a.support
    (fun v => (NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • powOneDefRFiltrationAlg p n v)
    fun v _ => ((mem_eqWeighted_iff_isWeightedHomogeneous_powOne p n).1 (actOn_genPt_defMap_fbar B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (powOneDefRFiltrationAlg p n) c).mul x2
  rw [zero_add] at h
  rw [aevalEqGtActOnGenPt, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem aevalEq_mem_wtEq_defMap (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) {γ : ℝ}
    {Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)} (hQ : Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 γ) :
    aevalEqGtActOnGenPt p n B Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h6 : wdeg p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := mem_wtEq_defMap_fbar p n
    ((mem_eqWeighted_iff_isWeightedHomogeneous_powOne p n).2 (isWeightedHomogeneous_powOne_aevalEq_monomial B a (Q.coeff a)))
  rwa [← wdeg_one_eq_weight, h6] at h

theorem aevalEq_comp_fbar_unit (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) :
    (aevalEqGtActOnGenPt p n B).comp
        (ev (ModP.Fbar p) (fun _ : Unit => n) (fun _ => genPt p (defMapAlgebraFact n) (ModP.Fbar p) 0)) =
      ev (ModP.Fbar p) (fun _ : Unit => n)
          (fun _ => NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [genPt_fbar_coeff_eq 0 w.2]
  exact aevalEq_eq_actOn_genPt B _

theorem actOn_genPt_defMap_fbar_zero_eq_mapAlgebra (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) :
    NSAux32.actOn B (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) 0 = mapAlgebraMapFbar p n (B 0 0) (B 0 1) := by
  simp only [NSAux32.actOn, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, NSAux32.fn274, mapAlgebraMapFbar]

theorem aevalEq_mem_spanWt_fbar (B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p))) {t : ℝ}
    {Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)}
    (hQ : Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) (ModP.Fbar p) 0) t) :
    aevalEqGtActOnGenPt p n B Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n (B 0 0) (B 0 1)) t := by
  have hle : spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) (ModP.Fbar p) 0) t ≤
      (spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n (B 0 0) (B 0 1)) t).comap
          (aevalEqGtActOnGenPt p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (aevalEq_comp_fbar_unit (n := n) B) P
    rw [AlgHom.comp_apply, actOn_genPt_defMap_fbar_zero_eq_mapAlgebra] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem factPrime21 : FactPrimeWittVector := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (ModP.Fbar p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨aevalEqGtActOnGenPt p n B, injective_aevalEq hB, fun γ Q hQ => aevalEq_mem_wtEq_defMap B hQ,
    fun t Q hQ => aevalEq_mem_spanWt_fbar B hQ⟩

end ExplicitBounds2.RothTheorem2
