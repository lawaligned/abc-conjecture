module

public import Arithmetic.CoreLib.ProjLine.TheoremSubStepEqUnit
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAnd4
open MetricCone ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (s : OnePoint K)

omit [Infinite K] in
theorem app_unit_step_le {M' : FinSystem.{0} K} (π : AppFintypeSub M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((fn54 R x).step a) ≤ (fn54 R y).step a := by
  simp only [fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le]
  split_ifs
  exacts [le_top, h _, (π.appBotEqBot Unit).le]

theorem app_unit_invSmul_step {M' : FinSystem.{0} K} (π : AppFintypeSub M M') (Λ : Struct34 K) (z' : OnePoint K → bool2 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((invSmulEqGt Λ N z s f).step a) ≤ (invSmulEqGt Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.zero_lt26 f).ne'
  rw [invSmulEqGt, invSmulEqGt, RFiltration.smul_step_step (inv_ne_zero hQ), RFiltration.smul_step_step (inv_ne_zero hQ)]
  refine π.app_unit_step_le_step (eqGtSmulEq Λ N z f) (eqGtSmulEq Λ N z' f) rfl (fun v b => ?_) (ne_zero34 _) _
  refine app_unit_step_le π (fun c => ?_) _ b
  rw [RFiltration.smul_step_step hQ, RFiltration.smul_step_step hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, Struct34.eq196]

theorem lax {M' : FinSystem.{0} K} (π : AppFintypeSub M M') (z' : OnePoint K → bool2 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((frobLimit p N z s).step a) ≤ (frobLimit p N z' s).step a :=
  RFiltration.step_le_step2 (π.app Unit).mono (fun _ _ h => π.subLe h) (tendsto_invSmul_frobIter_atTop p N z s) (tendsto_invSmul_frobIter_atTop p N z' s)
    (app_unit_invSmul_step N z s π _ z' hz) a

theorem sum_mem_inner__le_inner__frobLimit (V : bool2 M) : ∑ v ∈ N, inner_ V (z v) ≤ inner_ V (frobLimit p N z s) := by
  simpa only [inner__eq_inner_ V] using sum_mem_inner__le2 p N z s V

theorem frobLimit_eq_gt_theoremSub (A : subUnitAbbrev M) (hA : inner_ (RFiltration.indic A) (frobLimit p N z s) ≤ ∑ v ∈ N, inner_ (RFiltration.indic A) (z v)) :
    frobLimit p N (fun v => theoremSubUnit A ⊥ bot_le (z v)) s = theoremSubUnit A ⊥ bot_le (frobLimit p N z s) := by
  obtain ⟨π, hπ⟩ := app_bot_eq_boxProd A
  refine RFiltration.eq388 (fun a => ?_) ?_
  · have := lax p N (fun v => theoremSubUnit A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [theoremSub_step_eq_unit, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := surjective6 A ⊥ bot_le Unit ((frobLimit p N (fun v => theoremSubUnit A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, boxProd_unit_eq_gt_eq] at this
    rw [← hT, ← unit_eq_unit2]
    exact (eq52 A ⊥ bot_le Unit).mono this
  · simpa only [frobLimit_average_eq_sum, theoremSub_average_eq_inner_, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4, sub_zero] using hA

theorem frobLimit_step_le_frobLimit {M' : FinSystem.{0} K} {J : Type} (A : J → subUnitAbbrev M) (ρ : ∀ j, AppFintypeSub (fn148 (A j) ⊥ bot_le) M')
    (eq53 : subUnitAbbrev M → subUnitAbbrev M') (hgr : ∀ S H, eq53 S ≤ H ↔ ∀ j, (ρ j).app Unit (eq52 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, inner_ (RFiltration.indic (A j)) (frobLimit p N z s) ≤ ∑ v ∈ N, inner_ (RFiltration.indic (A j)) (z v))
    (z' : OnePoint K → bool2 M') (hz : ∀ v a, (z' v).step a = eq53 ((z v).step a)) (a : ℝ) :
    eq53 ((frobLimit p N z s).step a) ≤ (frobLimit p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← theoremSub_step_eq_unit, ← frobLimit_eq_gt_theoremSub p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem frobLimit_card_mul {R : ℝ} (hz : ∀ v ∈ N, (z v).Eq5 R) : (frobLimit p N z s).Eq5 (N.card * R) := by
  have const : ∀ c : ℝ, frobLimit p N (fun _ => (RFiltration.const c : bool2 M)) s = RFiltration.const (N.card * c) := fun c => by
    have := frobLimit_eq_gt_aux p N (fun _ => (0 : bool2 M)) s fun _ => c
    simpa only [frobLimit_eq_gt_zero, RFiltration.zero_rFiltration_aux_eq, Finset.sum_const, nsmul_eq_mul] using this
  refine RFiltration.iff_const_sub_rFiltration.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact frobLimit_step_le_frobLimit_step p N _ _ s (fun v fn94 => (RFiltration.iff_const_sub_rFiltration.1 (hz v fn94)).1) a
  · rw [← const]
    exact frobLimit_step_le_frobLimit_step p N _ _ s (fun v fn94 => (RFiltration.iff_const_sub_rFiltration.1 (hz v fn94)).2) a

theorem dist_theoremSub_top_le_top_frobLimit_eq_gt {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).Eq5 R) (O : subUnitAbbrev M) :
    dist (theoremSubUnit ⊤ O le_top (frobLimit p N z s)) (frobLimit p N (fun v => theoremSubUnit ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, nrm (z v)) * √(FinSystem.dimOf O) := by
  obtain ⟨π, hπ⟩ := app_eq_top O
  have le := lax p N z s π (fun v => theoremSubUnit ⊤ O le_top (z v)) fun v _ a => by rw [hπ, theoremSub_step_eq_unit]
  rw [hπ] at le
  refine (RFiltration.dist_pow_le_mul_average_sub_average (theoremSub _ _ _ (frobLimit_card_mul p N z s hz))
    (frobLimit_card_mul p N _ s fun v fn94 => theoremSub _ _ _ (hz v fn94)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 : nrm (RFiltration.indic O) = √(FinSystem.dimOf O) := by
    rw [← FinSystem.eq_dimOf, ← RFiltration.nrm_indic_pow_eq, Real.sqrt_sq (zero_le_nrm _)]
  have h₁ : inner_ (RFiltration.indic O) (frobLimit p N z s) ≤ √(FinSystem.dimOf O) * ∑ v ∈ N, nrm (z v) :=
    (le_abs_self _).trans ((abs_inner__abs_le_nrm_mul_nrm _ _).trans
      (h6 ▸ mul_le_mul_of_nonneg_left (nrm_frobLimit_le_sum_mem_nrm p N z s) (zero_le_nrm _)))
  have h₂ : -∑ v ∈ N, inner_ (RFiltration.indic O) (z v) ≤ √(FinSystem.dimOf O) * ∑ v ∈ N, nrm (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (h6 ▸ abs_inner__abs_le_nrm_mul_nrm _ _)
  simp only [frobLimit_average_eq_sum, theoremSub_average_eq_inner_, RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem and_and_dist_aux {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).aux11 A) < ε := by
  have := tendsto_finsetSum N fun v _ => RFiltration.tendsto_eq_gt_dist_aux_atTop_zero (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end CoreLib.ModP.NSAnd4
