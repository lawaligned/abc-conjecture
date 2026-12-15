import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def
import Arithmetic.V.Genus2ExistsGenus

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]

private theorem struct_algebraicNumbers2 (C : Struct21 Ω) : NS287.V.Struct69 AlgebraicNumbers2 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem algebraicNumbers2_sub_algebraMap (C : Struct21 Ω) (b : AlgebraicNumbers2) : AlgebraicNumbers2⟮C.t - algebraMap AlgebraicNumbers2 Ω b⟯ = AlgebraicNumbers2⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self AlgebraicNumbers2 C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b))
      (IntermediateField.algebraMap_mem AlgebraicNumbers2⟮C.t - algebraMap AlgebraicNumbers2 Ω b⟯ b)

private theorem transcendental_algebraicNumbers2_sub_algebraMap (C : Struct21 Ω) (b : AlgebraicNumbers2) :
    Transcendental AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b) := by
  have := struct_algebraicNumbers2 C
  rw [NS287.V.transcendental_iff_not_mem_range]
  rintro ⟨a, h⟩
  exact (NS287.V.transcendental_iff_not_mem_range.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem varWt_algebraicNumbers2_sub_algebraMap (C : Struct21 Ω) (b : AlgebraicNumbers2) :
    (NS287.V.varWt AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b))⁺.degree = C.finrankAlgebraicNumbers2Def := by
  have := struct_algebraicNumbers2 C
  rw [NS287.V.varWt_degree_eq_finrank (transcendental_algebraicNumbers2_sub_algebraMap C b)]
  exact_mod_cast congrArg (fun L : IntermediateField AlgebraicNumbers2 Ω => finrank L Ω) (algebraicNumbers2_sub_algebraMap C b)

private theorem varWt_algebraicNumbers2_sub_algebraMap2 (C : Struct21 Ω) {v : NS287.V.fn3 AlgebraicNumbers2 Ω} {b : AlgebraicNumbers2} {e : ℕ} (h : C.Over v b e) :
    (NS287.V.varWt AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b))⁺ v = e := by
  have := struct_algebraicNumbers2 C
  change (NS287.V.varWt AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b) v)⁺ = e
  rw [NS287.V.varWt_eq, NS287.V.eq_sub3 h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem sum_mem_le_degree {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem fieldAlgebra4 : FieldAlgebraAlgebraicNumbers2 := by
  intro Ω _ _ C
  have := struct_algebraicNumbers2 C
  change (∀ v : NS287.V.fn3 AlgebraicNumbers2 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : NS287.V.fn3 AlgebraicNumbers2 Ω) b e, C.Over v b e → e ≤ C.finrankAlgebraicNumbers2Def) ∧
    (∀ b, {v : NS287.V.fn3 AlgebraicNumbers2 Ω | ∃ e, C.Over v b e}.encard ≤ C.finrankAlgebraicNumbers2Def) ∧
    ∀ w : Ω, (∀ v : NS287.V.fn3 AlgebraicNumbers2 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgebraicNumbers2 {C.t}) w
  refine ⟨fun P fn94 => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.one_sub_algebraMap_lt_one (f := C.t) fn94
    have h0 : C.t - algebraMap AlgebraicNumbers2 Ω (P.ev C.t) ≠ 0 := fun e =>
      transcendental_algebraicNumbers2_sub_algebraMap C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.zero_lt_lt h0).2 hb
    refine ⟨P.ev C.t, (P.fn66 (C.t - algebraMap AlgebraicNumbers2 Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.one_eq10 h0, Int.toNat_of_nonneg hpos.le]
  · have hle := sum_mem_le_degree (posPart_nonneg (NS287.V.varWt AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b))) {v}
    rw [Finset.sum_singleton, varWt_algebraicNumbers2_sub_algebraMap2 C h, varWt_algebraicNumbers2_sub_algebraMap] at hle
    exact_mod_cast hle
  · set D := (NS287.V.varWt AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b))⁺ with hD
    have hsub : {v : NS287.V.fn3 AlgebraicNumbers2 Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (NS287.V.fn3 AlgebraicNumbers2 Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, varWt_algebraicNumbers2_sub_algebraMap2 C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := sum_mem_le_degree (posPart_nonneg (NS287.V.varWt AlgebraicNumbers2 (C.t - algebraMap AlgebraicNumbers2 Ω b))) hfin.toFinset
    rw [varWt_algebraicNumbers2_sub_algebraMap] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v fn94 => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 fn94
      rw [hD, varWt_algebraicNumbers2_sub_algebraMap2 C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact NS287.V.isIntegral6 _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton AlgebraicNumbers2 C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers2 C.t, C.transcendental⟩

end ExplicitBounds2.NSOneAlgebraMap
