module

public import Arithmetic.CoreLib.Networks.EvalMonoidHomCompCarrierEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSTypeEqGt
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ} {j n : ℕ}
  {s : ImpImp4 BitIdx ρ κ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}

abbrev absTheoremZero (s : ImpImp4 BitIdx ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem sum_mem_abs_eqGt {M : ℝ} (h6 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, TypeEqGt s τ r i) → ∑ i ∈ U, ∏ k, absTheoremZero s (r k) (i k) ≤ M)
    (a : Fin n → StructVariableDef ρ κ I j) (W : Finset (BoolAbbrevFinset E → Fin n → StructVariableDef ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(eqGtEq7 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, eqGtEq7 s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, x2⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := typeEq_and_eq x2
  let U : Finset (Fin n → κ) := {i | TypeEqGt s τ r i}
  have hU (i) (hi : i ∈ U) : TypeEqGt s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(eqGtEq7 s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => fn22 s E r i ω, |(eqGtEq7 s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := typeEq_and_eq (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := eq_and_eq4 ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, absTheoremZero s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (eq_and_eq2 (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).eqGt_eq_prod, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem sum_mem_abs_eqGt_of_exists_fin (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), TypeEqGt s τ r₀ i₀ ∧ ∀ (a : Fin n → StructVariableDef ρ κ I j)
      (W : Finset (BoolAbbrevFinset E → Fin n → StructVariableDef ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(eqGtEq7 s I E j n τ x : ℝ)| ≤
        Real.exp (mulSumDiv (absTheoremZero s) n (fn202 r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := typeEq h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => TypeEqGt s τ p.1 p.2)
    (fun p => mulSumDiv (absTheoremZero s) n (fn202 p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, sum_mem_abs_eqGt (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine sum_mem_le_add r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (sum_mem_prod_le_exp_mulSum (absTheoremZero s) hn r (fn202 r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end CoreLib.Networks.NSTypeEqGt
