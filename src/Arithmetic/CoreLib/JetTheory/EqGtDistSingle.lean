module
public import Arithmetic.CoreLib.NSAbsFinEq.ExistsStructLam
import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
import Arithmetic.CoreLib.NSAbsFinEq.NrmCombPowEq
import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtInner

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAddFintypeLam
open NSAbsFinEq MetricCone

theorem totalOf_eq (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : NSAbsFinEq.totalOf n κ a = NSAbsFinEq.totalOf n 1 a * κ := by
  simp only [NSAbsFinEq.totalOf, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nrm_pow_eq_sum {ζ : Struct71 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : AddFintypeDecidableEq ζ κ κ₁ l) {E : σ → Omega → ZMod (p ^ n)}
    (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    nrm (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * eqMin σ n 1 x y * a y) * κ := by
  rw [← inner__eq_nrm_pow2, h.gram E a a hE]
  simp only [Finset.sum_mul, NSAux19.eqMin_eq_eqMin_one σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem pred_add_totalOf_one {ζ ζ' : Struct71 W n} {κ κ' e δ r : ℝ} {α γ : σ} (h6 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (imp2 : ∀ E : σ → Omega → ZMod (p ^ n), (IsUniform fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → Omega → ZMod (p ^ n), (IsUniform fun ω α => E α ω) → nrm (ζ E a) ≤ r)
    (h : Pred40 ζ κ α γ a k e) :
    Pred40 ζ' κ' α γ a k (e + (NSAbsFinEq.totalOf n 1 (fun j => a (α, j)) - NSAbsFinEq.totalOf n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, IsUniform fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using NSAddFintype.isUniform_eq_gt4 hE h6 isUnit_one (N v)
  have test := NSAddFintype.isUniform_eq_gt4 hE h6 hβ χ
  have inj : Function.Injective fun v => algebraMapZModAlgebraicClosure (zModDefStruct (N v)) := NSAddFintype.injective_algebraMap_eq.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (imp2 E hE)
  have hr : 0 ≤ r := (zero_le_nrm _).trans (size E hE)
  have filterLe_eq_gt_add : ∀ E : σ → Omega → ZMod (p ^ n), (IsUniform fun ω α => E α ω) → nrm (ζ' E a) ≤ nrm (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [imp2 E hE, show dist (ζ E a) 0 = nrm (ζ E a) from rfl])
  obtain ⟨subLe, bound⟩ := dist_frobLimit_le_sum W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algebraMapZModAlgebraicClosure s)
  have h8 := subLe.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (imp2 _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8 bound'
  set h := frobLimitImageExtend p (fun v => algebraMapZModAlgebraicClosure (zModDefStruct (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algebraMapZModAlgebraicClosure s)
  set h' := frobLimitImageExtend p (fun v => algebraMapZModAlgebraicClosure (zModDefStruct (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algebraMapZModAlgebraicClosure s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : inner_ h w - inner_ h w' ≤ k * r * δ := (inner__sub_inner__le_nrm_mul_dist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ imp2 _ test) dist_nonneg (by positivity))
  have second : inner_ w' h - inner_ w' h' ≤ (r + δ) * (k * δ) := (inner__sub_inner__le_nrm_mul_dist w' h h').trans
    (mul_le_mul ((filterLe_eq_gt_add _ test).trans (by linarith [size _ test])) h8 dist_nonneg (by positivity))
  have square : nrm (ζ' E a) ^ 2 ≤ nrm (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (zero_le_nrm _) (filterLe_eq_gt_add E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [inner__eq_inner_ w' h, inner__eq_inner_ w' h'] at second
  rw [totalOf_eq n κ, totalOf_eq n κ] at main
  rw [totalOf_eq n κ', totalOf_eq n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) {ζ : ∀ p : ℕ × Nat.Primes, Struct71 (p := p.2) (S.A.res p.2) R.n}

abbrev GtZeroComapEq (ζ : ∀ p : ℕ × Nat.Primes, Struct71 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.comapEqGtOneDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → Omega → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniform (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem nrm_le_mul_lam_of_exists_comapEq {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.comapEqGtOneDef,
    ∀ E : σ → Omega → ZMod ((p.2 : ℕ) ^ R.n), (IsUniform fun ω α => E α ω) → nrm (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * eqMin σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.tendstoEqGtImpDiv.comp R.tendsto_comapEq_filter).const_mul g).eventually_le_const (lt_add_one _), S.addFintype,
    NSAux19.zero_lt_lam (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← nrm_pow_eq_sum hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem pred_imp_one_mul {imp4 : ℕ → ℝ} (lim : Tendsto (fun i => imp4 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (imp2 : GtZeroComapEq S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (h6 : α ≠ γ) (ha : field33 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.comapEqGtOneDef, Pred40 (ζ p) (imp4 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := nrm_le_mul_lam_of_exists_comapEq S a
  set t := ∑ q, (a q : ℝ)
  set m := NSAbsFinEq.totalOf R.n 1 (fun j => a (α, j)) - NSAbsFinEq.totalOf R.n 1 fun j => a (γ, j)
  have h8 : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const h8).and self_mem_nhdsWithin).exists
  have fn97 := ((S.tendstoEqGtImpDiv.sub lim).const_mul m).comp R.tendsto_comapEq_filter
  rw [sub_self, mul_zero] at fn97
  filter_upwards [S.field123 α γ a k _ h6 ha h8, imp2 x hx, size, fn97.eventually_le_const h8, NSAux19.zero_lt_lam (S := S)]
    with p eq23 imp2 size fn97 pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (pred_add_totalOf_one h6 (fun E => imp2 E a) size eq23 E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at fn97
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem eq_gt_dist_single_one_single_one (imp2 : GtZeroComapEq S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → Omega → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.comapEqGtOneDef, IsUniform fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.comapEqGtOneDef]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [imp2 ε hε, hE] with p imp2 hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (imp2 (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem eq_gt_dist_single (imp2 : GtZeroComapEq S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → Omega → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.comapEqGtOneDef, IsUniform fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.comapEqGtOneDef] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.comapEqGtOneDef] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (eq_gt_dist_single_one_single_one imp2 hE j))

end CoreLib.JetTheory.NSAddFintypeLam
