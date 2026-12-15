module

public import Arithmetic.CoreLib.Networks.ImpAbbrevAbbrevAux

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B V : Type} {D : FintypeDecidableEqFintypeDecidableEqFintype B}

def elimPosElim (D : FintypeDecidableEqFintypeDecidableEqFintype B) : Q D → Plane := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.fn267 j)) D.fn200)

open Classical in
def absExistsEqInrAnd (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_absExists (v : V) : (Sum.inl v : V ⊕ Q D) ∉ absExistsEqInrAnd V r := by simp [absExistsEqInrAnd]
@[simp] theorem inr_mem_absExists_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ absExistsEqInrAnd V r ↔ r q := by simp [absExistsEqInrAnd]

theorem absExists_subset_absExists2 (h : ∀ q, r q → r' q) : absExistsEqInrAnd V r ⊆ absExistsEqInrAnd V r' := by
  rintro (v | q) hp
  · exact absurd hp (inl_not_mem_absExists v)
  · exact inr_mem_absExists_iff.2 (h q (inr_mem_absExists_iff.1 hp))

theorem elimPos_absExists_finset_eq (y : V → Plane) : D.elimPosElimEqGt y '' (absExistsEqInrAnd V r : Finset _) = elimPosElim D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inl_not_mem_absExists v)
    · exact ⟨q, inr_mem_absExists_iff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_mem_absExists_iff.2 hq, rfl⟩

theorem isBounded_elimPos_abs (r : Q D → Prop) : Bornology.IsBounded (elimPosElim D '' {q | r q}) := (Set.toFinite _).isBounded

theorem isBounded_absEq (b : B) : Bornology.IsBounded (D.absEqNodePos b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem elimPos_abs_isLeft_and (b : B) : elimPosElim D '' {q | q.isLeft ∧ fn180 D q = b} = D.absEqNodePos b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem mul_elimPos_abs_eq (j : D.J) : mul6 (elimPosElim D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.fn115 j := by
  rw [FintypeDecidableEqFintypeDecidableEqFintype.fn115, ← halfPerimeter_eq_dist, halfPerimeter_eq_mul_range2]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem mul_elimPos_abs_eq_zero (q₀ : Q D) : mul6 (elimPosElim D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, mul_eq_zero19]

theorem mul_elimPos_abs_elimEq [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.And3 ε γ₀) (i : D.C) :
    mul6 (elimPosElim D '' {q | elimEqGtSomeEq D q = some i}) ≤ mul6 (D.pos '' {a | D.impOption a = some i}) := by
  refine mul_le_mul10 ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.fn267 j, (hD.impOptionEqSome j).trans hq, rfl⟩
  · exact nomatch hq

theorem mul_elimPos_abs_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.And3 ε γ₀) {b : B} (h : ∀ q, r q → fn180 D q = b) :
    mul6 (elimPosElim D '' {q | r q}) ≤ mul6 (D.absEqNodePos b) := by
  rw [← mul_convexHull_eq_mul (isBounded_absEq b)]
  refine mul_le_mul10 ?_ (isBounded_convexHull.2 (isBounded_absEq b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.fn267 j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.mem9 j

end CoreLib.Networks.NSAux2
