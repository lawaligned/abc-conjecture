import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem3
import Arithmetic.ExplicitBounds.FinsetImpOne

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

def GlobalSystemDegreeFnFinsetPrimes17 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    Pred52 S Z a y e p m → Pred52 S Z a y.average2 e p m

theorem globalSystem67 : GlobalSystemDegreeFnFinsetPrimes17 := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := globalSystem93 S Z _ y e p m h
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  have hc : (S.eq32 P E a).average2 = S.eq32 P E a := by
    simp [RFiltration.average2, (S.memAddFintypeLam P hP).mean E a hE.1]
  simpa only [hc] using hq P hP h6 E hE

def GlobalSystemDegreeFnFinsetPrimes5 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    Pred52 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → Pred52 S Z a y e p m

theorem globalSystem24 : GlobalSystemDegreeFnFinsetPrimes5 := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  dsimp only
  rw [(S.memAddFintypeLam P hP).sub E i a hE.1 ha]
  exact hq P hP h6 (E ∘ i) (fintypeDecidable6 _ Z E p hE i)

def GlobalSystemDegreeFnFinsetPrimes20 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    Pred52 S Z a y e p m → Pred52 S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem globalSystem84 : GlobalSystemDegreeFnFinsetPrimes20 := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  dsimp only
  rw [GlobalSystem.pushforwardEq_smul_eq_smul, (S.memAddFintypeLam P hP).smul E ξ a hE.1, MetricCone.dist_smul_eq_mul_dist]
  exact mul_le_mul_of_nonneg_left (hq P hP h6 E hE) ξ.coe_nonneg

def GlobalSystemDegreeFnFinsetPrimes11 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    Pred52 S Z a y e p m →
        Pred46 S Z (fun P E => S.field128 P E a) y (e + S.field21 * ∑ x, (a x : ℝ)) p m

theorem globalSystem71 : GlobalSystemDegreeFnFinsetPrimes11 := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  calc dist (A.pushforwardEqRes P y) (S.field128 P E a)
      ≤ dist (A.pushforwardEqRes P y) (S.eq32 P E a) + dist (S.eq32 P E a) (S.field128 P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.field21 * ∑ x, (a x : ℝ) := add_le_add (hq P hP h6 E hE)
        ((dist_comm _ _).le.trans (S.memFintypeDecidableEq P hP E a hE.1))

def GlobalSystemDegreeFnFinsetPrimes2 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, fn162 (fun j => a (α, j)) l ≤ fn162 (fun j => a (γ, j)) l) →
    (Pred52 S Z a y e p m → Pred52 S (updateEqGt Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (Pred52 S (updateEqGt Z α γ β χ) a y e p m → Pred52 S Z a y e p (m + 2 *
          T))

theorem globalSystem69 : GlobalSystemDegreeFnFinsetPrimes2 := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T x3 hβ hT x4
  have hunit := globalSystem38 S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => globalSystem83 S _ _ _ _ (globalSystem9 S _ _ _ _ h hunit) le_rfl ?_,
    fun h => globalSystem83 S _ _ _ _ (globalSystem9 S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' x2
    obtain ⟨E, hE, rfl⟩ := fintypeDecidable32 _ Z E' p α γ β χ x3 hu x2
    dsimp only
    rw [(S.memAddFintypeLam P hP).eq_gt E a α γ _ _ x3 hu hE.1 x4]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.memAddFintypeLam P hP).eq_gt E a α γ _ _ x3 hu hE.1 x4]
    exact h _ (fintypeDecidable30 _ Z E p α γ β χ hE x3 hu)

def GlobalSystemDegreeFnFinsetPrimes7 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    Pred52 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    Pred52 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem globalSystem25 : GlobalSystemDegreeFnFinsetPrimes7 := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := globalSystem38 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine globalSystem83 S _ _ _ _ (globalSystem9 S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' x2
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := fintypeDecidable27 _ (fun α ω => β α * Z α ω) E' p Z Φ x2
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have h8 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← h8, S.memFintypeDecidableEq2 P hP _ a u hE.1]
  exact h _ hE

end ExplicitBounds2.NSEqGtExists
