module

public import Arithmetic.CoreLib.ModP.InPolarOfRV

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSPred10
open MetricCone Convexity
variable {Γ Δ Θ : Type}

theorem factorsThru3 (Z : Omega → Γ) : FactorsThru Z Z := fun _ _ e => e
theorem factorsThru_paired3 (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z (paired Z Z') := fun _ _ e => congrArg Prod.fst e
theorem factorsThru_paired (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z' (paired Z Z') := fun _ _ e => congrArg Prod.snd e
theorem factorsThru (f : Γ → Δ) (Z : Omega → Γ) : FactorsThru (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem indep10 {Z : Omega → Γ} {Y : Omega → Δ} {Y' : Omega → Θ} (h : Indep Z (paired Y Y')) : Indep Z Y :=
  h.mono (factorsThru3 Z) (factorsThru_paired3 Y Y')
theorem indep8 {Z : Omega → Γ} {Y : Omega → Δ} {Y' : Omega → Θ} (h : Indep Z (paired Y Y')) : Indep Z Y' :=
  h.mono (factorsThru3 Z) (factorsThru_paired Y Y')

theorem and_permute {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') : ∃ (g : Ren) (I I' : Finset CoordIdx),
    Disjoint I I' ∧ DependsOn (permute g Z) (I : Set CoordIdx) ∧ DependsOn (permute g Z') (I' : Set CoordIdx) := by
  obtain ⟨B, hB, hB'⟩ := h.aux426
  have back : ∀ {Θ : Type} {Y : VarT CoordIdx} {V : Omega → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (permute B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← VarT.move_le_move_iff B.g.1, ker_permute_eq_move, ← VarT.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.permute B.g⁻¹).aux258
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, dependsOn_set_coordIdx_iff.2 (back hB),
    dependsOn_set_coordIdx_iff.2 ((ofCoords_eq_ofCoords_offPart A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem dependsOn2 {Z : Omega → Γ} {Z' : Omega → Δ} {I : Set CoordIdx} (h : DependsOn Z I) (h' : FactorsThru Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem factorsThru_permute {Z : Omega → Γ} {Z' : Omega → Δ} (h : FactorsThru Z' Z) (g : Ren) : FactorsThru (permute g Z') (permute g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem permute_eq5 {E E' : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (i1 : IsUniform E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : Ren, permute g E = E' ∧ permute g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.paired h.2.1) (i1.1.paired h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, i1.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem nrm_eq_nrm2 {K : Type} [Field K] {W : FieldSystem K} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {E E' : Omega → Γ}
    (hE : IsUniform E) (i1 : IsUniform E') : nrm (x E) = nrm (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 i1.1 fun c => by rw [hE.2, i1.2]
  rw [← hx g E hE, nrm, nrm, ← dist_smul g, smul_zero_eq_zero3]

variable [AddCommGroup Γ]
theorem shift {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z) (κ : Δ → Γ) :
    IsUniform (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.eq_gt hE fun z => Equiv.addRight (κ z)

structure Pred9 (A D : Omega → Γ) (Z : Omega → Δ) : Prop where
  isUniform2 : IsUniform A
  isUniform3 : IsUniform D
  indA : Indep A (paired D Z)
  indep2 : Indep D Z

theorem pred62 {A : Omega → Γ} {Z : Omega → Δ} (hA : IsUniform A) (h : Indep A Z) : ∃ D, Pred9 A D Z := by
  obtain ⟨D, hD, ind⟩ := isUniform_and_indep_of_exists_omega Γ (hA.1.paired h.2.1)
  exact ⟨D, hA, hD, (ind.eq520 h).2, indep8 ind⟩

namespace Pred9
variable {A D : Omega → Γ} {Z : Omega → Δ} (h : Pred9 A D Z)
include h
omit [AddCommGroup Γ] in
theorem indep_paired2 : Indep D (paired A Z) := (h.indA.eq520 h.indep2).2
omit [AddCommGroup Γ] in
theorem indep9 : Indep A Z := indep8 h.indA
omit [AddCommGroup Γ] in
theorem isUniform : IsUniform (paired A D) := isUniform_paired_iff_isUniform.2 ⟨h.isUniform2, h.isUniform3, indep10 h.indA⟩
theorem left (κ : Γ × Δ → Γ) : Pred9 (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.isUniform2 h.indA κ).1, h.isUniform3, (shift h.isUniform2 h.indA κ).2, h.indep2⟩
theorem right (κ : Δ → Γ) : Pred9 A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.isUniform2, (shift h.isUniform3 h.indep2 κ).1,
    h.indA.mono (factorsThru3 A) (factorsThru (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (paired D Z)),
    (shift h.isUniform3 h.indep2 κ).2⟩
end Pred9

end CoreLib.ModP.NSPred10
