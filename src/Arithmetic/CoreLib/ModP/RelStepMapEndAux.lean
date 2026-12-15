module

public import Arithmetic.CoreLib.ModP.StepLeStep
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero
public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
open ProjLine FinSystem MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem dist_aux_one_eq (x : M.F) : dist (x.aux30 1) x = √M.totalOf := by
  rw [← Real.sqrt_sq dist_nonneg, dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, RFiltration.inner__aux_eq_inner_, RFiltration.inner__aux_eq_inner__add_mul_average,
    RFiltration.inner__aux_eq_inner_, RFiltration.aux_average_eq_average]
  congr 1
  rw [show CoreLib.totalOf (M.Sub Unit) = M.totalOf from rfl]
  ring

theorem dist_le_one_add_sqrt_totalOf (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (fn54 R z) z ≤ √M.totalOf + 1 := by
  filter_upwards [(RFiltration.tendsto_eq_gt_dist_aux_atTop_zero z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.aux11 R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (RFiltration.dist_aux_le_mul_sqrt_totalOf one_pos _).trans_eq (one_mul _)

theorem nrm_pow_sub_nrm {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (nrm x ^ 2 - nrm y ^ 2) / 2 ≤ 4 * c * (nrm z + 2 * c) := by
  have h₁ : nrm x ≤ dist x z + nrm z := dist_triangle x z 0
  have h₂ : nrm y ≤ dist y z + nrm z := dist_triangle y z 0
  have h₃ : nrm z ≤ dist y z + nrm y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (nrm x - nrm y) * (nrm x + nrm y) ≤ 4 * c * (2 * nrm z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (zero_le_nrm x) (zero_le_nrm y)) (by positivity)
  linarith

namespace Struct47
variable (S : Struct47 M)

theorem dimOf_iSup_pred_le_dimOf_step_mul {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    dimOf (S.G.iSupGeDef H ⊓ S.Pred53 θ H) ≤ dimOf (S.L₀.step (H * S.h)) - dimOf (S.L₀.step (H * S.h + θ)) := by
  have h := dimOf_add_dimOf_eq_dimOf_add_dimOf (S.G.iSupGeDef H ⊓ S.Pred53 θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.iSupGeDef H ⊓ S.Pred53 θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.Pred53 θ H), Pred53, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.iSupGeDef H ⊓ S.Pred53 θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, dimOf_bot_sub_eq] at h
  linarith [dimOf_le_dimOf2 le]

theorem dimOf_iSup_pred_le (hh : 0 < S.h) (ha : ∀ a, S.L₀.lawOn {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → dimOf (iSupLtLtSub S.G (S.Pred53 θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((RFiltration.tendsto_eq_gt_step_atTop_zero S.L₀).eventually_le_const h3).and
    ((RFiltration.tendsto_eq_gt_step_atTop_zero S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (dimOf (S.L₀.step (H * S.h)) - dimOf (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuousAt_eq_gt_step (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (dimOf_iSup_pred_le_dimOf_iSup_add _).trans ?_⟩
  have t₀ : dimOf (S.G.iSupGeDef N) ≤ ε / 3 := by
    rw [S.ge]; exact (dimOf_le_dimOf2 (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : dimOf (S.G.ltLt (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (dimOf_le_dimOf2 (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.dimOf_iSup_pred_le_dimOf_step_mul h H]

variable [Infinite K]

def Le4 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : Pred8 M, dist (T.eq27.eqGtTheoremPred.eq20 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem nrm_pow_sub_nrm_of_exists_ge (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.Le4 v Λ → ∀ᶠ R in atTop,
    (nrm (S.fn225 hΛ R).x₁ ^ 2 - nrm ((S.fn225 hΛ R).eq27.eqGtTheoremPred.eq20 v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.totalOf + 1 with hc
  have μ := Real.sqrt_nonneg M.totalOf
  refine ⟨4 * c * (nrm S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [dist_le_one_add_sqrt_totalOf (Λ • S.L₀), dist_le_one_add_sqrt_totalOf (Λ • S.L₁),
    dist_le_one_add_sqrt_totalOf ((Λ • S.L').aux30 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (fn54 R ((Λ • S.L').aux30 1)) ((Λ • S.L').aux30 1) (Λ • S.L')
  rw [dist_aux_one_eq] at d''
  have hx : dist (S.fn225 hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.fn225 hΛ R).eq27.eqGtTheoremPred.eq20 v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (nrm_pow_sub_nrm hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [nrm_smul_eq_mul_nrm, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem rel_step_mapEnd_aux {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (fn94 : v ≠ 0) (hfix : ∀ e, S.Le4 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ModularVal.rel ((S.L₁.step β).mapEnd (S.G.aux43 (mulAddModP K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ dimOf (iSupLtLtSub S.G (S.Pred53 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.nrm_pow_sub_nrm_of_exists_ge v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + dimOf (iSupLtLtSub S.G (S.Pred53 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.rel_step_mapEnd_aux_mulAdd_sub_one p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ fn94).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem mulAdd_sub_one {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.lawOn {a} = 0) {v : K × K} (fn94 : v ≠ 0)
    (hfix : ∀ e, S.Le4 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).mapEnd (S.G.aux43 (mulAddModP K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => ModularVal.le161 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.dimOf_iSup_pred_le (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (ModularVal.rel_le_rel3 _ (S.L₁.anti (by linarith))).trans
    ((S.rel_step_mapEnd_aux p hh fn94 hfix n a β N).trans (h₁ (by positivity)))

end Struct47
end CoreLib.ModP.NSMapEndLe
