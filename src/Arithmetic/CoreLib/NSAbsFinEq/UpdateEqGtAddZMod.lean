module

public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveEqGtZMod
public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSStruct3
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → impOmegaImp}
  (E : ∀ p : ℕ × Nat.Primes, σ → Omega → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev updateEqGtAddZMod (u : ℤ) : S.Pred55 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev updateEqGtOneZMod (s₁ s₂ : impTheoremOmega) : S.Pred55 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : impTheoremOmega}

theorem isUniform_update_add_eq (hE : R.IsUniformEqGtAnd Z E) (h6 : α ≠ γ) (u : ℤ) :
    R.IsUniformEqGtAnd (Function.update Z α (Z α + (fun _ => u : impTheoremOmega) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.eq_gt h6 (β := 1) (χ := fun _ => u) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (.of_forall fun _ => one_ne_zero)

theorem dist_le_sum_dist_and_nrm_le (hN : Function.Injective N) (u u' : Fin k → S.Pred55) (s₁ s₂ : impTheoremOmega) : ∀ᶠ p in R.comapEqGtOneDef,
    dist (fn296 N u s₁ s₂ p) (fn296 N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      MetricCone.nrm (fn296 N u s₁ s₂ p) ≤ ∑ v, MetricCone.nrm (u v p) :=
  (injective_eq_gt_zMod R hN).mono fun p hp =>
    dist_frobLimit_le_sum (S.A.res p.2).mass p.2 (injective_algebraMap_eq.comp hp) (fun v => u v p) (fun v => u' v p) (algebraMapZModAlgebraicClosure (fn75 s₁ s₂ p))

theorem nrm_nrm (hE : R.IsUniformEqGtAnd Z E) (h6 : α ≠ γ) (hN : Function.Injective N) (h₂ : R.Exists2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.comapEqGtOneDef,
    MetricCone.nrm (fn296 N (fun v => updateEqGtAddZMod S E α γ w (N v)) s₁ s₂ p) ≤ k * MetricCone.nrm (updateEqGtOneZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [dist_le_sum_dist_and_nrm_le S hN (fun v => updateEqGtAddZMod S E α γ w (N v)) 0 s₁ s₂, S.addFintype,
    eventually_all.2 fun v => (isUniform_update_add_eq hE h6 (N v)).1, (hE.eq_gt h6 (χ := s₁) h₂ unit).1] with p subLe zeta node point
  refine subLe.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => nrm_eq_nrm9 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem mul_nrm_updateEq_pow (hn : 0 < R.n) (hE : R.IsUniformEqGtAnd Z E) (h6 : α ≠ γ) (hN : Function.Injective N)
    (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.Exists2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.comapEqGtOneDef,
    k * MetricCone.nrm (updateEqGtOneZMod S E α γ w s₁ s₂ p) ^ 2 -
        (totalOf R.n (S.imp4 p.1) (fun j => w (α, j)) - totalOf R.n (S.imp4 p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      MetricCone.inner_ (fn296 N (fun v => updateEqGtAddZMod S E α γ w (N v)) s₁ s₂ p) (updateEqGtOneZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [S.field123 α γ w k ε h6 hw hε, S.addFintype, hE.1, (hE.eq_gt h6 (χ := s₁) h₂ unit).1,
    injective_eq_gt_zMod R hN, one_ne_zero3 h₂ unit, R.not_dvd_one2 s₂ h₂ unit] with p c2 zeta isUniform point inj ne x2
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 x2).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (fn75 s₁ s₂ p) isUniform
    (by simpa only [zMod_pow_eq_zMod hn] using inj) isUnit
    (by rw [zMod_pow_eq_zMod hn, zMod_pow_eq_zMod hn, div_mul_cancel₀ _ ne])
  simp only [zMod_pow_eq_zMod hn] at bound
  rwa [nrm_eq_nrm9 zeta point isUniform w]

end CoreLib.NSAbsFinEq.NSStruct3
