module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure

@[expose] public section

open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux19
open MetricCone

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem only_eq {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem eqMin_eq_eqMin_one (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    eqMin σ n κ x y = eqMin σ n 1 x y * κ := by
  simp only [eqMin]
  split_ifs <;> simp

theorem isUniform15 {Γ : Type} [Fintype Γ] {E : Unit → Omega → Γ} (h : IsUniform fun ω α => E α ω) : IsUniform (E ()) :=
  (ModP.isUniform_eq_gt_iff.1 h).1 ()

theorem dist_aux_le_mul {L : Type*} [ValLattice L] (x y : RFiltration L) (A : ℝ≥0) :
    dist x (x.aux11 A) ≤ 2 * dist x y + dist y (y.aux11 A) := by
  have short := (RFiltration.lipschitzWith_one_aux A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.aux11 A) (x.aux11 A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : Struct71 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : AddFintypeDecidableEq ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod (p ^ n)}
  (hE : IsUniform fun ω α => E α ω)
include h hE

theorem zero_eq_zero6 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, MetricCone.zero_smul']

theorem single_eq_comp_only (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_aux_mul_le (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : MetricCone.nrm (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).aux11 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have x2 := pow_le_pow_left₀ (MetricCone.zero_le_nrm _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).aux11 (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith

end CoreLib.NSAbsFinEq.NSAux19
