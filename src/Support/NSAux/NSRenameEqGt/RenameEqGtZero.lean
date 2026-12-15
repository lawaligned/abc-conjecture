module
public import Support.NSAux.NSFn.WeightMulSubEqWeight
public import Support.NSAux.NSActOnMem.ActOnMemSupportedAbs
public import Support.NSAux.NSAbsInlEq.AbsInlEqGtCoeff
public import Support.NSAux.ConstantCoeffEqZeroOfExistsField
public import Support.NSAux.NSEqCarrierEq.StructMulAddTrans

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

namespace NSRenameEqGt

theorem rename_eq_gt_zero {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : Pred19 (pow5 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v fn94
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 fn94
    have h1 := (Finsupp.le_weight_of_ne_zero' (pow5 p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [pow5] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [pow5] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end NSRenameEqGt
open NSRenameEqGt

end NSAux32
