import Arithmetic.ExplicitBounds.NSFactPrimeAnd.OneNamespaceDefPred
import Arithmetic.CoreLib.NSAbsFinEq.EqGtIffPrimesEq

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

private theorem isUniform_eq_gt_update {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω) {α γ : σ}
    (h6 : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    IsUniform fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (ModP.cardDiv2 (NSPred7.fn31 α γ b c)
    (NSPred7.surjective3 h6 hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [NSPred7.fn31]
  · simp [NSPred7.fn31, hδ]

def FactPrimeNeZeroModPSystemStruct : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (n : ℕ) (ζ : Struct71 W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → Omega → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    AddFintypeDecidableEq ζ κ κ₁ l → Pred40 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → IsUniform (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (frobLimitImageExtend (K := AlgebraicClosure (ZMod p)) p (fun v => algebraMapZModAlgebraicClosure (N v : ZMod p)) u
        (algebraMapZModAlgebraicClosure ((s₁ : ZMod p) / s₂))) ≤ b →
    let x2 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := nrm (ζ E a)
    let δ := k * e₀ + b
    let μ := totalOf n κ (fun j => a (α, j)) - totalOf n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ inner_ x (ζ x2 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ x2 a) ≤ δ / k + √(2 * μ / k) ∧
      nrm x ≤ k * r + δ

theorem factPrime29 : FactPrimeNeZeroModPSystemStruct := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn h6 hk hE hN hs₂ hu hx
  dsimp only
  have h8 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [NSStruct3.zMod_pow_eq_zMod hn] using hN) hunit
    (by rw [NSStruct3.zMod_pow_eq_zMod hn, NSStruct3.zMod_pow_eq_zMod hn, div_mul_cancel₀ _ h8])
  simp only [NSStruct3.zMod_pow_eq_zMod hn] at bound
  have h9 : ∀ v, IsUniform fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using isUniform_eq_gt_update hE h6 isUnit_one (N v : ZMod (p ^ n))
  have x2 := NSStruct3.nrm_eq_nrm9 hζ (isUniform_eq_gt_update hE h6 hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := algebraMapZModAlgebraicClosure ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := frobLimitImageExtend (K := AlgebraicClosure (ZMod p)) p (fun v => algebraMapZModAlgebraicClosure (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => algebraMapZModAlgebraicClosure (N v : ZMod p) :=
    NSStruct3.injective_algebraMap_eq.comp hN
  have h10 : nrm h ≤ k * nrm (ζ E a) := (dist_frobLimit_le_sum W.mass p hinj z z s).2.trans_eq <| by
    simp [z, NSStruct3.nrm_eq_nrm9 hζ (h9 _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have h11 : dist x h ≤ k * e₀ + b := by
    linarith [(dist_frobLimit_le_sum W.mass p hinj u z s).1,
      dist_triangle x (frobLimitImageExtend (K := AlgebraicClosure (ZMod p)) p (fun v => algebraMapZModAlgebraicClosure (N v : ZMod p)) u s) h]
  have hip : k * nrm (ζ E a) ^ 2 - (totalOf n κ (fun j => a (α, j)) - totalOf n κ (fun j => a (γ, j)) + e)
      ≤ inner_ h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have h14 := NSStruct3.mul_pow_sub_mul_le_inner__and hk h10 x2 hip h11
  refine ⟨h14.1, h14.2, ?_⟩
  have hx₀ : nrm x = dist x 0 := rfl
  have hh₀ : nrm h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end ExplicitBounds2.NSFactPrimeAnd
