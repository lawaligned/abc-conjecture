module

public import Arithmetic.CoreLib.NSAbsFinEq.FintypeImpUniv
public import Arithmetic.CoreLib.NSAbsFinEq.FilterLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSDivNeAnd

open ConeActMulAction

variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → impOmegaImp} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem nrm_eq_nrm12 (eqGt5 : fn2 R Z) (hF : fn2 R F) (w : σ × Fin R.n → ℝ≥0) : nrm (W.K F w) = nrm (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_pow_eq, W.toConeActMulAction.inner__eq_sum_fin eqGt5, W.toConeActMulAction.inner__eq_sum_fin hF]

omit [DecidableEq σ] in
theorem sum_mul_totalOf_eq (hn : 0 < R.n) (hF : ∀ δ, R.Pred45 (F δ) (f δ)) (hi : R.EqGtISup F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.fn65 (f δ)) (hu : R.ImpOneLe F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * totalOf R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toConeActMulAction.mulDefEqFieldSub * dist x (W.K F w) ≤ W.D x := by
  have eq37 : fn2 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.sum_mul_inner__one hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have subLe := MetricSpaceZeroMulAction.inner__sub_inner__le (W.toConeActMulAction.ζ 1 (F δ)) (W.K F w) x
  rw [W.toConeActMulAction.nrm_eq_mul_sqrt (hF δ), NNReal.coe_one, one_mul, MetricSpaceZeroMulAction.inner__eq_inner_, W.toConeActMulAction.inner__one_eq_totalOf eq37,
    MetricSpaceZeroMulAction.inner__eq_inner_, dist_comm] at subLe
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem fn249 {𝔭 : fn3} (h : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ fn270, R.Pred45 (𝔭.linForm (Z α) (Z γ)) fn270)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.linForm (Z α) (Z γ))) w = s) (hn : nrm s = nrm (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (totalOf R.n W.κ (fun j => w (α, j)) - totalOf R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toConeActMulAction.eq226 h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := nrm (W.K Z w) with hN
  have h8 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, imp2, mul2⟩ := W.fn265 Z z α γ w 𝔭 h6 eqGt5 hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have h9 : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at imp2
  have subLe := W.toConeActMulAction.field_sub_field_le h x s (W.ν 𝔭 (W.K Z w))
  rw [W.distEq 𝔭 _ h, ← hN] at subLe
  have x2 := mul_le_mul_of_nonneg_left (subLe.trans (mul_le_mul_of_nonneg_right imp2 h8)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left imp2 hC]

theorem update_linForm_eq (hn : 0 < R.n) {𝔭 : fn3} (h : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) (eqGt5 : R.LocAndFilterLe Z z)
    (h6 : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (h8 : R.fn65 (z α) = R.fn65 (z γ)) (hdt : 𝔭.depth R ≤ R.fn65 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) {fn270 : ℕ → ℝ} (hL : R.Pred45 (𝔭.linForm (Z α) (Z γ)) fn270)
    (h9 : R.fn65 fn270 = R.fn65 (z γ) + 𝔭.depth R) {Y : impOmegaImp} {y : ℕ → ℝ} (hY : R.Pred45 Y y) (hy : R.fn65 y = R.fn65 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.linForm (Z α) (Z γ))) (hi : R.EqGtISup F)
    (hu : R.ImpOneLe F (Function.update (Function.update (fun δ => R.fn65 (z δ)) γ (R.fn65 (z γ) - 𝔭.depth R)) α
      (R.fn65 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.linForm (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.linForm (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.fn65 (z δ)) γ (R.fn65 (z γ) - 𝔭.depth R)) α
    (R.fn65 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α fn270
  have data : ∀ δ, R.Pred45 (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.fn65 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, h9.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne h6.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨eqGt5.pred16 δ, (eqGt5.2.1 δ).zero_le_and_lt3.1, le_rfl⟩
  have eq37 : fn2 R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toConeActMulAction.mulDefEqFieldSub :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine fn249 W h hd eqGt5 h6 hz hw ⟨_, hL⟩ hK (nrm_eq_nrm12 W (fn2.aux433 eqGt5) eq37 w) hC fun x => ?_
  have low := sum_mul_totalOf_eq W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_update_sub_add h6 (fun δ => R.fn65 (z δ)) _ _ h8, ← W.eq_sum_totalOf_eq hn eqGt5, ← ht] at low

end CoreLib.NSAbsFinEq.NSDivNeAnd
