import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard
import Arithmetic.ExplicitBounds.ZeroZero.DistGeZeroInv

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def absInlEqGtAdd (u : ℤ) (c : Struct4 dep → ℕ) (v : DepBoolDep K dep → ℤ) :
    DepBoolDep K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (eq4 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def updateDepAdd (u : ℤ) (β : Struct4 dep) (i : ℕ) (v : DepBoolDep K dep → ℤ) :
    DepBoolDep K dep → ℤ :=
  Function.update v (eq4 K dep β (i + 1)) (v (eq4 K dep β (i + 1)) + u * v (eq4 K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem absInl_dep_zero_eq (u : ℤ) : absInlEqGtAdd K dep u 0 = id := by
  funext v x
  cases x <;> simp [absInlEqGtAdd]

omit [Fintype ι] [DecidableEq ι] in
private theorem absInl_dep_eq_gt (u : ℤ) :
    absInlEqGtAdd K dep u (fun β => mulPowAdd K τ (G.Struct4.eq38 β)) = eqGt11 K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem dep_add_one_eq_inl (β : Struct4 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    eq4 K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  dep_one_add_one (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem absInl_dep_eq_sum (u : ℤ) (c : Struct4 dep → ℕ) (v : DepBoolDep K dep → ℤ)
    (β : Struct4 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    absInlEqGtAdd K dep u c v (eq4 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (eq4 K dep β k) := by
  cases i with
  | zero => simp [absInlEqGtAdd, eq4]
  | succ j =>
    rw [dep_add_one_eq_inl β (by omega)]
    simp [absInlEqGtAdd, hi]

omit [Fintype ι] in
private theorem absInl_dep_add_single (u : ℤ) (c : Struct4 dep → ℕ) (β : Struct4 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    absInlEqGtAdd K dep u (c + Pi.single β 1) =
      updateDepAdd K dep u β (c β) ∘ absInlEqGtAdd K dep u c := by
  funext v x
  have hr := dep_add_one_eq_inl (K := K) β hc
  simp only [Function.comp_apply, updateDepAdd]
  by_cases hx : x = eq4 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, absInl_dep_eq_sum u c v β le_rfl hc.le, hr]
    simp only [absInlEqGtAdd, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have h9 : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : Struct4 dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have h10 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [absInlEqGtAdd, h9]
    · rfl

private theorem pred_absInl_dep_mul (hs : ZeroLtDep K dep τ) {q : Nat.Primes}
    {Z : DepBoolDep K dep → omegaImpVariable} {pt : A.X q} {u : ℤ} {p δ : ℝ} (eqGt5 : ∀ α, Loc (Z α))
    (h6 : ∀ (β : Struct4 dep) (i : ℕ), i + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 β) →
      Pred61 Z pt (updateDepAdd K dep u β i) p δ) (N : ℕ) :
    ∀ c : Struct4 dep → ℕ, (∀ β, c β ≤ mulPowAdd K τ (G.Struct4.eq38 β)) → ∑ β, c β = N →
      Pred61 Z pt (absInlEqGtAdd K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [absInl_dep_zero_eq] using pred_zero10
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! h9
      simp [h9] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have x2 : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have h10 : ∀ β', c₀ β' ≤ mulPowAdd K τ (G.Struct4.eq38 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (one_le_mulPow_and hs (G.Struct4.eq38 β)).2.1
      omega
    have h8 := (ih c₀ h10 x2).comp eqGt5 (h6 β (c₀ β) htop)
    rw [← absInl_dep_add_single u c₀ β hQ, ← hsplit] at h8
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem pred_eqGt_dep_pow (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {q : Nat.Primes}
    {Z : DepBoolDep K dep → omegaImpVariable} {pt : A.X q} {u : ℤ} {p δ : ℝ} (eqGt5 : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (h6 : ∀ (β : Struct4 dep) (i : ℕ), i + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 β) → Pred61 Z pt
      (fun v => Function.update v (eq4 K dep β (i + 1))
        (v (eq4 K dep β (i + 1)) + u * v (eq4 K dep β i))) p δ) :
    Pred61 Z pt (eqGt11 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : Struct4 dep, mulPowAdd K τ (G.Struct4.eq38 β) ≤ K.Q ^ 15 :=
    calc ∑ β : Struct4 dep, mulPowAdd K τ (G.Struct4.eq38 β) ≤ ∑ _β : Struct4 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (one_le_mulPow_and hs _).2.1
      _ = Fintype.card (StructDepFin K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (card_depBool_dep_le_pow_and_card h hs).2.1
  have hN' : ((∑ β : Struct4 dep, mulPowAdd K τ (G.Struct4.eq38 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h8 := pred_absInl_dep_mul hs eqGt5 h6 _ _ (fun _ => le_rfl) rfl
  rw [absInl_dep_eq_gt] at h8
  exact h8.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end ExplicitBounds2.ZeroZero2
