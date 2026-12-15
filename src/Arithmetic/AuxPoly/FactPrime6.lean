import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.SubMulCoeffSingleOne

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet CoreLib.JetTheory.Jet.NSEq13

private abbrev mapAlgHomEqVarT (K : Type) [Field K] {r n : ℕ} (S : Set (VarT (constDep r n))) :
    Subalgebra K (Alg (Alg K (constDep r n)) (constDep r n)) :=
  (MvPolynomial.mapAlgHom (σ := VarT (constDep r n)) (supported K S).val).range

private theorem field_constDep_mem_mapAlg (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (VarT (constDep r n))}
    (hS : MemVarTConstDep S) {u : VarT (constDep r n)} (hu : u ∈ S) :
    field42 p (constDep r n) K (X u) ∈ mapAlgHomEqVarT K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ mapAlgHomEqVarT K S := fun t ht =>
    ⟨C ⟨X t, mvPolynomial_mem_supported2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : Alg (Alg K (constDep r n)) (constDep r n)) ∈ mapAlgHomEqVarT K S := fun t => ⟨X t, by simp⟩
  have hc : subMul p K u ∈ mapAlgHomEqVarT K S :=
    subMul_mem u (mapAlgHomEqVarT K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : field42 p (constDep r n) K (X u) = subMul p K u + C (X u) + X u := by rw [subMul]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem factPrime54 : FactPrimeFieldSetVarT := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (mapAlgHomEqVarT K S).comap (field42 p (constDep r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact field_constDep_mem_mapAlg p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = field42 p (constDep r n) K F := hG
  change ((field42 p (constDep r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end Arithmetic2.AuxPoly
