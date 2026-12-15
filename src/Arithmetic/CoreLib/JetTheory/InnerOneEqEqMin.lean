module

public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAddMul
open MetricCone CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → Omega → ZMod (p ^ n)}

def oneEqAndAddOne (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem oneEq_zero_eq_zero (α : τ) : oneEqAndAddOne n α 0 = 0 := funext fun q => by simp [oneEqAndAddOne]

omit [Fintype τ] in
theorem oneEq_add_one_eq_single_one (α : τ) (i : Fin n) : oneEqAndAddOne n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [oneEqAndAddOne, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : NSAbsFinEq.AddFintypeDecidableEq ζ κ κ₁ l) (hE : IsUniform fun ω α => E α ω)
include h hE

theorem zero_eq_zero6 : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem sum_mem_eq_bigSum {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = bigSum s fun k => ζ E (a k) := by
  rw [bigSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact zero_eq_zero6 h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem oneEq_add_one_eq (α : τ) (i : Fin n) : ζ E (oneEqAndAddOne n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (oneEqAndAddOne n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change oneEqAndAddOne n α (i + 1) (α, q.2) = _
  simp [oneEqAndAddOne, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem inner__add_eq_inner_ (a b c : τ × Fin n → ℝ≥0) : inner_ (ζ E a) (ζ E (b + c)) = inner_ (ζ E a) (ζ E b) + inner_ (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem inner__oneEq_eq_min (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    inner_ (ζ E (oneEqAndAddOne n α i)) (ζ E (oneEqAndAddOne n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [oneEq_zero_eq_zero, zero_eq_zero6 h hE]
  rcases k with _ | k
  · simp [oneEq_zero_eq_zero, zero_eq_zero6 h hE]
  rw [oneEq_add_one_eq_single_one α ⟨i, hi⟩, oneEq_add_one_eq_single_one γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [NSAbsFinEq.eqMin, min_add_add_right]

end CoreLib.JetTheory.TransferProp.NSAddMul
