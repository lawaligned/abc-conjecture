module

public import Arithmetic.CoreLib.ProjLine.TheoremSubUnit
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul
import Arithmetic.CoreLib.ModP.EqGtFrobLimitEqGtGeZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → bool2 M) (s : OnePoint K)
theorem inner__indic_step_frobLimit {V : bool2 M} (h : inner_ V (frobLimit p N z s) ≤ ∑ v ∈ N, inner_ V (z v)) (a : ℝ) :
    inner_ (RFiltration.indic (V.step a)) (frobLimit p N z s) ≤ ∑ v ∈ N, inner_ (RFiltration.indic (V.step a)) (z v) :=
  RFiltration.inner__indic_step_le_sum_mem_inner_ N (fun _ => NSAnd4.sum_mem_inner__le_inner__frobLimit p N z s _) (frobLimit_average_eq_sum p N z s) h a
theorem frobLimit_eq_frobLimit_eq (C : M.FinAddOne)
    (h : ∀ j, inner_ (RFiltration.indic (C.c j)) (frobLimit p N z s) ≤ ∑ v ∈ N, inner_ (RFiltration.indic (C.c j)) (z v)) :
    C.fn239 (frobLimit p N z s) = frobLimit p N (fun v => C.fn239 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := appFintype_castSucc_bot_bot_le C
  refine RFiltration.eq388 (NSAnd4.frobLimit_step_le_frobLimit p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.fn239 x).average = x.average := fun x => RFiltration.pushforward_average_eq_average _ _ _ x
  simp only [frobLimit_average_eq_sum, mean, le_refl]
theorem dist_frobLimit_eq_gt {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : subUnitAbbrev M, FinSystem.dimOf O ≤ δ →
    dist (frobLimit p N (fun v => theoremSubUnit ⊤ O le_top (z v)) s) (theoremSubUnit ⊤ O le_top (frobLimit p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := NSAnd4.and_and_dist_aux N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → bool2 M, w = fun v => (z v).aux11 A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, nrm (w v)) := ⟨_, rfl⟩
  have h6 : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => zero_le_nrm _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (dist_frobLimit_le_sum_mem_dist p N (fun v => theoremSubUnit ⊤ O le_top (z v)) (fun v => theoremSubUnit ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => dist_theoremSub_le_dist _ _ _ _ _)
  have h₂ := (dist_theoremSub_le_dist ⊤ O le_top _ _).trans (dist_frobLimit_le_sum_mem_dist p N z w s)
  have h₃ : dist (theoremSubUnit ⊤ O le_top (frobLimit p N w s)) (frobLimit p N (fun v => theoremSubUnit ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((NSAnd4.dist_theoremSub_top_le_top_frobLimit_eq_gt p N w s A.coe_nonneg (fun v _ => hw ▸ RFiltration.aux323 _ _) O).trans ?_)
    have root : √(FinSystem.dimOf O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (FinSystem.dimOf O)]
  have h₄ := dist_triangle4 (frobLimit p N (fun v => theoremSubUnit ⊤ O le_top (z v)) s)
    (frobLimit p N (fun v => theoremSubUnit ⊤ O le_top (w v)) s) (theoremSubUnit ⊤ O le_top (frobLimit p N w s)) (theoremSubUnit ⊤ O le_top (frobLimit p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem dist_frobLimit_aux_card (A : ℝ≥0) : dist (frobLimit p N z s) ((frobLimit p N z s).aux11 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).aux11 A) := by
  have aux241 : (frobLimit p N (fun v => (z v).aux11 A) s).Eq5 (N.card * A : ℝ≥0) := by
    simpa using NSAnd4.frobLimit_card_mul p N (fun v => (z v).aux11 A) s fun v _ => RFiltration.aux323 (z v) A
  exact (RFiltration.dist_aux_le_mul_dist aux241).trans (mul_le_mul_of_nonneg_left (dist_frobLimit_le_sum_mem_dist p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FinSystem.{0} K} {M' : FinSystem.{0} K} (U : FinSystem.Struct29 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).totalOf ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem gtZero_eq_gt_frobLimit (hx : ∀ v ∈ N, GtZeroExistsZero 𝒰 (x v)) : GtZeroExistsZero 𝒰 fun i => frobLimit p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := dist_aux_le N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (dist_frobLimit_aux_card p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem eq_gt_frobLimit_eq (hx : ∀ v ∈ N, GtZeroExistsZero 𝒰 (x v)) (y : OnePoint K → bool2 M') (hy : ∀ v ∈ N, Eq12 U (x v) (y v)) :
    Eq12 U (fun i => frobLimit p N (fun v => x v i) s) (frobLimit p N y s) := by
  obtain ⟨H, hH⟩ := (gtZero_eq_gt_frobLimit p N s hC x hx).aux422 U hC
  suffices h : ∀ ε > 0, dist H (frobLimit p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, imp2⟩ := NSAnd4.and4 p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have h6 : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (gtZero5 fun i => NSAnd4.aux110 (hw v i)).aux422 U hC
  have lim := NSAnd4.eq_gt_frobLimit_eq_gt_ge_zero p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at imp2 lim
  have gtZero : ∀ v, GtZeroExistsZero 𝒰 fun i => Q • w v i := fun v =>
    gtZero5 (R := Q * R) fun i => (NSAnd4.aux110 (hw v i)).smul Q
  have h₁ : dist H (frobLimit p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.dist_le4 hC (gtZero_eq_gt_frobLimit p N s hC x hx) (gtZero_eq_gt_frobLimit p N s hC _ fun v _ => gtZero v) lim <| imp2.mono fun i hi =>
      (dist_frobLimit_le_sum_mem_dist p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (frobLimit p N y s) (frobLimit p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (dist_frobLimit_le_sum_mem_dist p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v fn94 =>
      (hy v fn94).dist_le4 hC (hx v fn94) (gtZero v) ((hW v).smul h6) (imp2.mono fun i hi => hi v fn94)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (frobLimit p N y s) (frobLimit p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.CoreLib.ProjLine.iff_eq {x : ∀ i, (M i).F} (hx : RFiltration.GtZeroExistsZero 𝒰 x) (y : M'.F) : Eq12 U x y ↔ y = U.eq25 x := by
  have key : ∀ A : ℝ → (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.eqEq6 fun i => (x i).step b := fun A hA b => by
    rw [show A b = LatticeSystem.iInfOneComap fun i => (x i).step b from LatticeSystem.Sub.ext fun w => (hA b w).trans LatticeSystem.mem_iInf_one_iff_eq_gt_mem.symm]; rfl
  constructor
  · intro h
    refine RFiltration.ext (funext fun a => ?_)
    rw [h (fun b => LatticeSystem.iInfOneComap fun i => (x i).step b) (fun _ _ => LatticeSystem.mem_iInf_one_iff_eq_gt_mem) a, (U.clsEqEqEqMap_sup'Eq Unit).stepEq hx]
    rfl
  · rintro rfl A hA a
    rw [(U.clsEqEqEqMap_sup'Eq Unit).stepEq hx]
    simp only [key A hA, FinSystem.Struct29.clsEq_cls_eq_eqEq]
theorem frobLimit_eq_gt_eq_gt_frobLimit_eq (hx : ∀ v ∈ N, RFiltration.GtZeroExistsZero 𝒰 (x v)) :
    frobLimit p N (fun v => U.eq25 (x v)) s = U.eq25 fun i => frobLimit p N (fun v => x v i) s :=
  (iff_eq U (gtZero_eq_gt_frobLimit p N s hC x hx) _).1
    (eq_gt_frobLimit_eq p N s U hC x hx _ fun v fn94 => (iff_eq U (hx v fn94) _).2 rfl)
end Ultra
theorem eq_gt_unit_frobLimit {I : Type} {𝒰 : Ultrafilter I} (C : I → M.FinAddOne) {M' : FinSystem.{0} K}
    (U : FinSystem.Struct29 𝒰 (fun i => (C i).eq53) M') {V : bool2 M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : inner_ V (frobLimit p N z s) ≤ ∑ v ∈ N, inner_ V (z v)) :
    (U.eq54 fun i => (C i).eq54).unit2 (frobLimit p N z s) =
      frobLimit p N (fun v => (U.eq54 fun i => (C i).eq54).unit2 (z v)) s := by
  simp only [U.unit_eq_unit6]
  rw [frobLimit_eq_gt_eq_gt_frobLimit_eq p N s U (fun i => (C i).eq54.totalOf.le) (fun v i => (C i).eq54.unit2 (z v))
    fun v _ => FinSystem.Struct29.gtZero_eq_gt_unit _ _]
  congr 1
  funext i
  refine frobLimit_eq_frobLimit_eq p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul, one_mul, frobLimit_average_eq_sum, le_refl]
  · simp only [RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4, Finset.sum_const_zero, le_refl]
  · exact inner__indic_step_frobLimit p N z s h t
end CoreLib.ModP
