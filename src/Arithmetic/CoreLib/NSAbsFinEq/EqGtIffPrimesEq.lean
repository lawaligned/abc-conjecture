module

public import Arithmetic.CoreLib.NSAbsFinEq.EqFilterEqGtMul
public import Arithmetic.CoreLib.NSAbsFinEq.TendstoComapEqFilter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSPred7
open UltrafilterFilterLeAtTopImp

section Index
variable {σ : Type} [Fintype σ]

theorem prOf_le_prOf {A B : Omega → Prop} (h : ∀ ω, A ω → B ω) : prOf A ≤ prOf B := measureReal_mono fun ω => h ω

theorem zero_le_prOf2 (A : Omega → Prop) : 0 ≤ prOf A := measureReal_nonneg

theorem iSup_map_eq_gt2 {Z : σ → Omega → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    iSupSetAbs (eqGt12.map fun ω α => Z α ω % Q α) (Measure.pi fun α => uniformOnIcoZero (Q α)) ≤
      iSupSetAbs (eqGt12.map fun ω α => Z α ω) p + iSupSetAbs (p.map fun x α => x α % Q α) (Measure.pi fun α => uniformOnIcoZero (Q α)) := by
  have := fun α => isProbabilityMeasure_uniformOn2 (hQ α)
  exact (iSup_le_iSup_add _ _ _).trans (add_le_add (iSup_map_eq_gt_map_le_iSup (ModP.Loc.piProd l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem map_eq_gt_eq_gt_uniformOn {E : Omega → σ → ZMod q} (h : IsUniform E) :
    eqGt12.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => uniformOnIcoZero q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasure_uniformOn2 (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable2 l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniformOn_real_eq_mem (Set.finite_Ico _ _), hc]
  by_cases h8 : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (h8 α).1 (h8 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [h8]
  · obtain ⟨α, hα⟩ := not_forall.1 h8
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem iSup_map_eq_gt_mod_eq_gt {Z : σ → Omega → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → Omega → ZMod q} (h : IsUniform fun ω α => E α ω) :
    iSupSetAbs (eqGt12.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformOnIcoZero q) ≤
      prOf fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← map_eq_gt_eq_gt_uniformOn h]
  refine (iSup_map_le_real ((ModP.Loc.piProd l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun h6 => hcon ⟨α, h6⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem zMod_isUniform_eq_gt_of_exists {Z : σ → Omega → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → Omega → ZMod q,
    (IsUniform fun ω α => E α ω) ∧ (prOf fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      iSupSetAbs (eqGt12.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformOnIcoZero q) := by
  obtain ⟨E₀, -, -, h8, -⟩ := ModP.disjoint_and_isUniform_and_oneEq (σ → ZMod q) ∅
  have h9 : Loc fun ω α => (Z α ω : ZMod q) := (ModP.Loc.piProd l).comp fun x α => (x α : ZMod q)
  have h10 : Loc fun ω α => Z α ω % (q : ℤ) := (ModP.Loc.piProd l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h8.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := h8.1
  obtain ⟨I', hI'⟩ := h9
  obtain ⟨g, -, hg⟩ := ModP.renaming_one_and_prOf (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := iSupSetAbs (eqGt12.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformOnIcoZero q)) fun A => by
      rw [← map_eq_gt_eq_gt_uniformOn h8, iSup_eq_iSup6]
      have h := (abs_sub_le_iff.1 (abs_real_sub_real (eqGt12.map fun ω α => ((E₀ ω α).val : ℤ))
        (eqGt12.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable2 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable2 h10) MeasurableSet.of_discrete] at h
      simpa [prOf] using h
  exact ⟨fun α ω => permute g E₀ ω α, h8.permute g, (prOf_le_prOf fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def fn31 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem surjective3 [DecidableEq σ] {α γ : σ} (h6 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (fn31 α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [fn31, hδ, h6.symm, ← mul_assoc, hb']
  · simp [fn31, hδ]

end Hom

variable {R : UltrafilterFilterLeAtTopImp} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem prime3 : ∀ᶠ p in R.setsEqAbs, p.2.Prime := by
  filter_upwards [R.mem_window_one, R.tendsto_setsEq_filter.eventually (tendsto_filter_atTop.eventually_ge_atTop 1)] with p h tendstoAtTop
  exact (R.aux384 h tendstoAtTop).1

theorem eq_setsEq_iff_primes {f g : ℕ × ℕ → ℝ} :
    f =O[R.setsEqAbs] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.comapEqGtOneDef] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.comapEq_iff_setsEq_prime]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, prime3] with p hp hP using hp hP

theorem eqGt_iff_primes_eq {Z : σ → impOmegaImp} : R.EqGtISup Z ↔
    (fun p : ℕ × Nat.Primes => iSupSetAbs (eqGt12.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => uniformOnIcoZero (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.comapEqGtOneDef] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact eq_setsEq_iff_primes

theorem one_mul_pow_le : ∀ᶠ p in R.comapEqGtOneDef, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logPowAbbrev p.1) := by
  rw [R.comapEq_iff_setsEq_prime]
  have x2 := (Real.tendsto_log_atTop.comp (tendsto_filter_atTop (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.mem_window_one, R.tendsto_setsEq_filter.eventually (tendsto_filter_atTop.eventually_ge_atTop 2), R.tendsto_setsEq_filter.eventually x2]
    with p h tendstoAtTop hl _
  have hP := (R.aux384 h (by linarith)).2.2.1
  have h8 : 0 < R.J p.1 := by linarith
  have h9 : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have h10 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log h8]
        ring
    _ ≤ Real.exp (R.logPowAbbrev p.1) := by
        rw [logPowAbbrev, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl h10)

theorem mul_le_exp {z : ℕ → ℝ} (hz : R.FilterLeAnd z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.Exists2 (fn274 Q))
    (h : R.fn65 (fun i => Real.log (Q i)) < R.fn65 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have x2 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_atTop
  have h₁ := x2.add hQ.tendsto_eq_gt_log_eq.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendsto6 h, zero_lt7] with i hi tendstoAtTop
  have h8 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right tendstoAtTop, ← Real.log_mul tendstoAtTop.ne' h8.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos tendstoAtTop h8)).1 hi).le

theorem isUnit_one_zMod_pow {u : impTheoremOmega} (hu : R.Exists2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.comapEqGtOneDef, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.not_dvd_one2 u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem isUniform_eq_gt_eq [DecidableEq σ] [DecidableEq τ] {Z : σ → impOmegaImp} {E} (h : R.IsUniformEqGtAnd Z E) {Z' : τ → impOmegaImp}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.comapEqGtOneDef, Function.Surjective (Φ p))
    (eqGt5 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.IsUniformEqGtAnd Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, eq170 h.2 (fun _ => zero_le_prOf2 _) (Eventually.of_forall fun p => prOf_le_prOf fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (ModP.cardDiv2 _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun h6 => hcon ⟨α, h6⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (eqGt5 p ω)) β)

end CoreLib.NSAbsFinEq.NSPred7
