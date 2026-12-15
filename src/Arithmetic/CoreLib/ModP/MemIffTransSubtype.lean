module

public import Arithmetic.CoreLib.ModP.NonemptyEqEqNonemptyEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIffMem
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

def MemIffMem (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def transSubtypeTheorem (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem memIff_transSubtype (N : Finset (OnePoint K)) : MemIffMem (transSubtypeTheorem N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [transSubtypeTheorem]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem MemIffMem.mem61 (h : MemIffMem nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem MemIffMem.sum_eq_sum4 (h : MemIffMem nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem MemIffMem.fn113 [DecidableEq (OnePoint K)] (h : MemIffMem nd N) (r : OnePoint K ↪ OnePoint K) :
    MemIffMem (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem MemIffMem.eq_eqEq {k' : ℕ} {arg21 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : MemIffMem nd N)
    (h' : MemIffMem arg21 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, arg21 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, arg21 w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.mem61 v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, fn94⟩ := (h _).1 hN
  exact hw ⟨v, arg21.injective ((he v).trans fn94)⟩
end Sets

variable [Infinite K] (h : MemIffMem nd N) (z : OnePoint K → bool2 M) (s : OnePoint K)
include h

theorem MemIffMem.eqPt_eq_eqPt_eq (R : ℕ) : eqPtPointOfDef N z R s = eqPtPointOfVariable nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, field49⟩ := h.eq_eqEq (memIff_transSubtype N) subset_rfl
  exact eqPt_eq_eqPt (arg21 := transSubtypeTheorem N) (y' := fun v => z (transSubtypeTheorem N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (field49 w hw ((memIff_transSubtype N).mem61 w)).elim

theorem MemIffMem.invSmul_eq_mulPow_eq (Λ : Struct34 K) : invSmulEqGt Λ N z s = mulPowTheoremFinOnePoint Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.fn113 (injectiveDefEq Λ f)).eqPt_eq_eqPt_eq (fun v => Λ.Q f • z (Λ.up f v)) (Λ.fn21 f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, injectiveDefEq, Function.Embedding.coeFn_mk, Λ.eq196] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem MemIffMem.frobLimit_eq_eq_gt (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    frobLimit p N z s = nonemptyEqZero p nd (fun v => z (nd v)) s := by
  rw [frobLimit, h.invSmul_eq_mulPow_eq, nonemptyEqZero]

end CoreLib.ModP.NSMemIffMem
