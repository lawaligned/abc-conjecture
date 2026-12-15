module

public import Arithmetic.CoreLib.ModP.NonemptyEqZero
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIffMem
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Struct34.frobIter K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → bool2 M) (s : OnePoint K)

theorem nonemptyEq_eq_eqPt {R : ℕ} (h : ∀ v, IntegralIn (y v) R) : nonemptyEqZero p nd y s = eqPtPointOfVariable nd y R s := by
  have h6 : (Λ).Q 0 = 1 := by rw [eq_ge_zero_pow, pow_zero]
  rw [nonemptyEq_eq (p := p) (f := 0) (R := R) nd s (by simpa [Pred59, h6] using h), eq41, h6, inv_one, one_smul,
    Struct34.zero_eq4]
  exact eqPt_eq_eqPt _ _ _ _ (.refl _) (fun v => Struct34.zero_eq4 _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem nonemptyEq_eq_nonemptyEq {arg21 : Fin k' ↪ OnePoint K} {y' : Fin k' → bool2 M} (e : Fin k ↪ Fin k') (hn : ∀ v, arg21 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : nonemptyEqZero p arg21 y' s = nonemptyEqZero p nd y s := by
  have level : mulPowTheoremFinOnePoint Λ arg21 y' s = mulPowTheoremFinOnePoint Λ nd y s := funext fun f => congrArg _ <|
    eqPt_eq_eqPt _ _ _ _ e (fun v => congrArg ((Λ).fn21 f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, MetricCone.smul_zero_eq_zero]
  rw [nonemptyEqZero, level, nonemptyEqZero]

theorem sum_inner__le_inner_ (u : bool2 M) : ∑ v, inner_ (y v) u ≤ inner_ (nonemptyEqZero p nd y s) u := by
  have cont : Continuous fun x : bool2 M => inner_ x u := continuous_eq_gt_inner__one.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendsto_atTop4 p (y v)))
    ((cont.tendsto _).comp (tendsto_mulPow_atTop_nonemptyEq p nd y s)) fun f => ?_
  simp only [Function.comp_apply, fn225, mulPowTheoremFinOnePoint, eq41, inner__smul_eq_mul_inner_, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_inner__le_inner__eqPt ..) (by positivity)

theorem nonemptyEq_average_eq_sum : (nonemptyEqZero p nd y s).average = ∑ v, (y v).average := by
  refine tendsto_nhds_unique ((RFiltration.continuous_average_rFiltration_imp.tendsto _).comp (tendsto_mulPow_atTop_nonemptyEq p nd y s))
    ((tendsto_finsetSum _ fun v _ => (RFiltration.continuous_average_rFiltration_imp.tendsto _).comp (tendsto_atTop4 p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, fn225, mulPowTheoremFinOnePoint, eq41, RFiltration.smul_average_eq_mul, eqPt_average_eq_sum, Finset.mul_sum]

theorem nonemptyEq_lawOn_eq_nonemptyEq (s' : OnePoint K) : (nonemptyEqZero p nd y s).lawOn = (nonemptyEqZero p nd y s').lawOn :=
  RFiltration.lawOn_eq_lawOn2 (tendsto_mulPow_atTop_nonemptyEq p nd y s) (tendsto_mulPow_atTop_nonemptyEq p nd y s') fun f a => by
    simp only [mulPowTheoremFinOnePoint, eq41, RFiltration.smul_step_step (inv_ne_zero (ne_zero24 Λ f))]
    exact eqPt_step_eq_eqPt ..

theorem nonemptyEq_le_nonemptyEq (h : ∀ v, y v ≤ y' v) : nonemptyEqZero p nd y s ≤ nonemptyEqZero p nd y' s :=
  RFiltration.isClosed_abs_one_le.mem_of_tendsto ((tendsto_mulPow_atTop_nonemptyEq p nd y s).prodMk_nhds (tendsto_mulPow_atTop_nonemptyEq p nd y' s))
    (.of_forall fun _ => RFiltration.smul_le_smul _ (eqPt_le_eqPt _ _ _ _ _ fun v => RFiltration.smul_le_smul _ (h v)))

theorem nonemptyEq_eq_gt_aux_div_eq_nonemptyEq {f R : ℕ} {w : Fin k → bool2 M} (h : Pred59 Λ f w R) (q : Fin k → ℤ) :
    nonemptyEqZero p nd (fun v => (w v).aux30 (q v / (Λ).Q f)) s = (nonemptyEqZero p nd w s).aux30 (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (ne_zero24 Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).aux30 (q v / (Λ).Q f) = ((Λ).Q f • w v).aux30 (q v) := fun v => by
    rw [RFiltration.smul_aux_eq_smul_aux_mul (ne_zero24 Λ f), mul_div_cancel₀ _ ne]
  have fn167 : Pred59 Λ f (fun v => (w v).aux30 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).aux30 (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [nonemptyEq_eq nd s fn167, nonemptyEq_eq nd s h, eq41, eq41, eqPt_eq_eqPt_aux _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(fn167 v).fn54, (h v).fn54, scale], RFiltration.smul_aux_eq_smul_aux_mul (inv_ne_zero (ne_zero24 Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendsto_eq_gt_mul (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem nonemptyEq_eq_gt_aux (c : Fin k → ℝ) :
    nonemptyEqZero p nd (fun v => (y v).aux30 (c v)) s = (nonemptyEqZero p nd y s).aux30 (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendsto_eq_gt_mul (c v)).comp (tendsto_eq_gt_atTop4 p)
  refine tendsto_nhds_unique
    (tendsto_eq_gt_nonemptyEq p nd s fun v => RFiltration.tendsto_eq_gt_aux (tendsto_atTop4 p (y v)) (lim v))
    ((RFiltration.tendsto_eq_gt_aux (tendsto_eq_gt_nonemptyEq p nd s fun v => tendsto_atTop4 p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (nonemptyEq_eq_gt_aux_div_eq_nonemptyEq p nd s (pred_eq_gt_mul_pow Λ f y) _).symm

theorem nonemptyEq_eq_zero_one (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → bool2 M) : nonemptyEqZero p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendsto_mulPow_atTop_nonemptyEq p nd y s) (((continuous_eq_gt_one.tendsto (y 0, y 1)).comp
    ((tendsto_atTop4 p (y 0)).prodMk_nhds (tendsto_atTop4 p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, fn225, mulPowTheoremFinOnePoint, eq41, eqPt_eq_zero_one, smul_eq_smul]

theorem nonemptyEq_eq_zero2 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → bool2 M) : nonemptyEqZero p nd y s = y 0 :=
  tendsto_nhds_unique (tendsto_mulPow_atTop_nonemptyEq p nd y s) ((tendsto_atTop4 p (y 0)).congr fun f => by
    simp only [fn225, mulPowTheoremFinOnePoint, eq41, eqPt_eq_zero2])

theorem nonemptyEq_eq_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → bool2 M) : nonemptyEqZero p nd y s = 0 := by
  rw [nonemptyEq_eq_eqPt p nd y s (R := 0) (fun v => v.elim0), eqPt_eq_zero]

theorem nonemptyEq_trans_injectiveDef_eq {f R : ℕ} {w : Fin k → bool2 M} (h : Pred59 Λ f w R) (e : ℕ) :
    nonemptyEqZero p (nd.trans (injectiveDefEq Λ e)) (fun v => (Λ).Q e • w v) ((Λ).fn21 e s) = (Λ).Q e • nonemptyEqZero p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, add_eq_mul]
  have fn167 : Pred59 Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [nonemptyEq_eq _ _ fn167, nonemptyEq_eq nd s h, ← add_pow_mul_eq2 nd s h e, eq41, eq41, add_eq_mul, mul_inv, mul_smul, smul_inv_smul_eq,
    ← add_eq11]
  exact congrArg _ (eqPt_eq_eqPt _ _ _ _ (.refl _) (fun v => (add_eq11 Λ f e _).symm)
    (fun v => (scale v).trans (by rw [add_eq_mul])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem nonemptyEq_trans_injectiveDef_eq_gt_smul_eq (e : ℕ) :
    nonemptyEqZero p (nd.trans (injectiveDefEq Λ e)) (fun v => (Λ).Q e • y v) ((Λ).fn21 e s) = (Λ).Q e • nonemptyEqZero p nd y s := by
  have cont : Continuous fun x : bool2 M => (Λ).Q e • x :=
    MetricCone.continuous_ge_zero_eq_gt_one_smul.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendsto_eq_gt_nonemptyEq p _ _ fun v => (cont.tendsto _).comp (tendsto_atTop4 p (y v)))
    (((cont.tendsto _).comp (tendsto_eq_gt_nonemptyEq p nd s fun v => tendsto_atTop4 p (y v))).congr fun f =>
      (nonemptyEq_trans_injectiveDef_eq p nd s (pred_eq_gt_mul_pow Λ f y) e).symm)

omit [Infinite K] in
theorem eq_map_symm_ringHom (f : ℕ) : (Λ).fn21 f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [Struct34.fn21, RingHom.coe_pow]
  rfl

theorem nonemptyEq_smul_eq_nonemptyEq [DecidableEq K] (γ : GL (Fin 2) K) {arg21 : Fin k ↪ OnePoint K} (h : ∀ v, arg21 v = γ • nd v) :
    nonemptyEqZero p arg21 y (γ • s) = nonemptyEqZero p nd y s := by
  have level : mulPowTheoremFinOnePoint Λ arg21 y (γ • s) = mulPowTheoremFinOnePoint Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).fn21 f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).fn21 f t := fun t => by
      rw [eq_map_symm_ringHom, OnePoint.map_smul]
    rw [mulPowTheoremFinOnePoint, mulPowTheoremFinOnePoint, eq41, eq41, root, eqPt_smul_eq_eqPt (nd.trans (injectiveDefEq Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).fn21 f) (h v)).trans (root _)]
  rw [nonemptyEqZero, level, nonemptyEqZero]

theorem nonemptyEq_eq_gt_eq {M' : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A) :
    nonemptyEqZero p nd (fun v => FinSystem.fn101 φ hφ (y v)) s = FinSystem.fn101 φ hφ (nonemptyEqZero p nd y s) := by
  refine tendsto_nhds_unique (tendsto_mulPow_atTop_nonemptyEq p nd _ s)
    ((((FinSystem.isometry4 φ hφ).continuous.tendsto _).comp (tendsto_mulPow_atTop_nonemptyEq p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, mulPowTheoremFinOnePoint, eq41, FinSystem.smul_eq_smul42, ← eqPt_eq_gt_eq]

end CoreLib.ModP.NSMemIffMem
