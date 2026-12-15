module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtSumMemMulLamDiv
public import Arithmetic.CoreLib.NSAbsFinEq.DefEqGtPushforwardEq
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.NSStruct.ContinuousAtEqGtGaussianReal
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.TopMemBot.PowMulRelStep

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone ModularVal

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.ImpImp2}
variable {V V' : S.PrimesResSub} {w : S.Pred55}

private theorem eq229 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.fintypeSubDimOfEq P U

private theorem red_sub_red_le_relIncl (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Struct70 U) (h' : S.A.Struct70 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.relInclOfToReal P U U' := by
  have fin := GlobalSystem.relIncl_ne P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (GlobalSystem.struct_aux2 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      castMat K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.field87 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (GlobalSystem.aux51 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FinSystem.rel_toReal_eq_dimOf le, ← GlobalSystem.relIncl_eq_relIncl_toReal, ← GlobalSystem.relIncl_eq_relIncl_fromCols] at bound
  simpa only [GlobalSystem.aux51, cast, S.A.sub7, LatticeSystem.Sub.oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq, FinSystem.eq_dimOf] using bound

theorem spread_red_le_relIncl (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Struct70 U) (h' : S.A.Struct70 U') :
    spread (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.relInclOfToReal P U U' ∧
    spread (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.relInclOfToReal P U U' := by
  have bound := red_sub_red_le_relIncl P h h'
  rw [spread_eq_spread2, spread_eq_sub ((S.A.red P).mono.le_map_sup U U'), spread_eq_sub ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := modular U U'
  have below := modular (S.A.red P U) (S.A.red P U')
  simp only [eq229] at bound below ⊢
  linarith

private theorem WordDegExists.sum_mem_relIncl_mul (h : S.WordDegExists T) (h' : S.WordDegExists T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.relInclOfToReal P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_eq_gt_sum_primes_log_mul h').eventually_le_const (lt_add_one _), NSAbsDivLam.one_le_lam S, NSAbsDivLam.one_le11 R,
    R.hU S.atTopLamLe, (R.tendstoAtTop.mono_left R.hU).eventually_ge_atTop (S.eqGtSum T T' + 1)] with i hi one tendstoAtTop range le24 s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le tendstoAtTop (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.relInclOfToReal P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.relInclOfToReal P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.eqGtSum T T' + 1) * (S.lam i * R.J i) := (sum_mem_log_mul_relIncl_le_sum (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ tendstoAtTop (by norm_num)

private theorem WordDegExists.tendsto_primes_eq_gt (h : S.WordDegExists T) (h' : S.WordDegExists T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.relInclOfToReal p.2 (T p.1) (T' p.1)) R.comapEqGtOneDef (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.relInclOfToReal P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.tendstoAtTop.mono_left R.hU).comp R.tendsto_comapEq_filter)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.one_le_one_div _ (.of_forall nonneg) (h.sum_mem_relIncl_mul h')) (tendsto_const_nhds.div_atTop top)

private theorem spread_le_spread_add_spread {L : Type*} [Lattice L] [ModularVal L] (a a' b b' : L) :
    spread (a ⊔ a') (b ⊔ b') ≤ spread a b + spread a' b' := by
  have right := spread_le_spread7 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [le_add18 (a ⊔ a') (b ⊔ a') (b ⊔ b'), spread_le_spread7 a b a']

private theorem spread_le_spread_add_spread2 {L : Type*} [Lattice L] [ModularVal L] (a a' b b' : L) :
    spread (a ⊓ a') (b ⊓ b') ≤ spread a b + spread a' b' := by
  have right := spread_le_spread4 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [le_add18 (a ⊓ a') (b ⊓ a') (b ⊓ b'), spread_le_spread4 a b a']

theorem WordDegTendstoPrimes.aux20 (h : S.WordDegTendstoPrimes T V) (h' : S.WordDegTendstoPrimes T' V') : S.WordDegTendstoPrimes (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.aux20 h'.tm, squeeze_zero (fun _ => zero_le_spread2 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_primes_eq_gt h'.tm).add (h.imp2.add h'.imp2))⟩
  exact (le_add18 _ _ _).trans
    (add_le_add (spread_red_le_relIncl p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (spread_le_spread_add_spread _ _ _ _))

theorem WordDegTendstoPrimes.aux41 (h : S.WordDegTendstoPrimes T V) (h' : S.WordDegTendstoPrimes T' V') : S.WordDegTendstoPrimes (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.aux41 h'.tm, squeeze_zero (fun _ => zero_le_spread2 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_primes_eq_gt h'.tm).add (h.imp2.add h'.imp2))⟩
  exact (le_add18 _ _ _).trans
    (add_le_add (spread_red_le_relIncl p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (spread_le_spread_add_spread2 _ _ _ _))

private theorem tendsto_primes_eq_gt_red_one_comapEq (T : S.ImpImp2) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.comapEqGtOneDef (𝓝 (val (S.eqEq6 T))) :=
  ((S.someAbbrevEqEq.tendsto_eq_gt4 T).comp R.tendsto_comapEq_filter).congr fun p => (eq229 p.2 _).symm

private theorem WordDegTendstoPrimes.tendsto_eq_gt4 (h : S.WordDegTendstoPrimes T V) : Tendsto (fun p => val (V p)) R.comapEqGtOneDef (𝓝 (val (S.eqEq6 T))) :=
  (tendsto_primes_eq_gt_red_one_comapEq T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_sub_abs_le3 _ _) h.imp2)

theorem WordDegTendstoPrimes.tendsto_eq_gt_rel_rel (h : S.WordDegTendstoPrimes T V) (h' : S.WordDegTendstoPrimes T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.comapEqGtOneDef (𝓝 (rel (S.eqEq6 T) (S.eqEq6 T'))) := by
  simp only [rel_eq_sub, ← eq68]
  exact (h.aux20 h').tendsto_eq_gt4.sub h'.tendsto_eq_gt4

private theorem zero_lt_lam : ∀ᶠ p in R.comapEqGtOneDef, (0 : ℝ) < S.lam p.1 :=
  R.tendsto_comapEq_filter.eventually ((NSAbsDivLam.tendstoLamAtTop S).eventually_gt_atTop 0)

private theorem tendsto_eq_gt6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((NSAbsDivLam.tendstoLamAtTop S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem Eq7.tendsto_eq_gt_rel_step_zero {w' : S.Pred55} (e : S.Eq7 w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.comapEqGtOneDef (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.comapEqGtOneDef (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.comapEqGtOneDef (𝓝 0) := by
  have field32 := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div field32 (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => zero_le_rel _ _) ?_ lim
  filter_upwards [field32.eventually_const_lt (sub_pos.2 lt), zero_lt_lam (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have h6 := RFiltration.pow_mul_rel_step (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at h6
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section NSMemIcoOne
variable (h : S.Def3 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.comapEqGtOneDef (𝓝 β))
include h hb

private theorem Def3.tendsto_eq_gt_rel_red_one_step (lt : β < γ) (hT : S.eqEq6 T ≤ (S.eqEq x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.comapEqGtOneDef (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.someAbbrevEqEq.cls_le_cls_iff.1 (hT.trans (Struct41.eqEq_step_le_eqEq hy (tendsto_eq_gt6 c) high))).comp R.tendsto_comapEq_filter
  have second := Eq7.tendsto_eq_gt_rel_step_zero e ((tendsto_eq_gt6 c).comp R.tendsto_comapEq_filter) hb low
  refine squeeze_zero (fun _ => zero_le_rel _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_le_rel_add_rel _ _ _).trans (add_le_add (rel_le_rel6 (S.A.red p.2).mono (eq229 p.2) _ _) le_rfl)

private theorem Def3.tendsto_eq_gt_rel_step_red_one (lt : γ < β) (hT : (S.eqEq x).step γ ≤ S.eqEq6 T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.comapEqGtOneDef (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := Eq7.tendsto_eq_gt_rel_step_zero (Eq7.symm e) hb ((tendsto_eq_gt6 γ).comp R.tendsto_comapEq_filter) lt
  have second := (S.someAbbrevEqEq.cls_le_cls_iff.1 ((Struct41.eqEq_step_le_eq_gt hy (tendsto_eq_gt6 γ) le_rfl).trans hT)).comp R.tendsto_comapEq_filter
  refine squeeze_zero (fun _ => zero_le_rel _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_le_rel_add_rel _ _ _).trans (add_le_add le_rfl (rel_le_rel6 (S.A.red p.2).mono (eq229 p.2) _ _))

private theorem Def3.eqEq_step_le (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.comapEqGtOneDef (𝓝 G)) : val ((S.eqEq x).step γ) ≤ G := by
  have lim := hG.add (h.tendsto_eq_gt_rel_red_one_step hb lt (S.eqEq_eqOne_eq _).le)
  rw [add_zero] at lim
  rw [← S.eqEq_eqOne_eq ((S.eqEq x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendsto_primes_eq_gt_red_one_comapEq _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((sub_eq_rel_sub _ _).trans_le (sub_le_self _ (zero_le_rel _ _)))

private theorem Def3.le_eqEq_step (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.comapEqGtOneDef (𝓝 G)) : G ≤ val ((S.eqEq x).step γ) := by
  have lim := (tendsto_primes_eq_gt_red_one_comapEq (S.eqOne3 ((S.eqEq x).step γ))).add (h.tendsto_eq_gt_rel_step_red_one hb lt (S.eqEq_eqOne_eq _).ge)
  rw [add_zero, S.eqEq_eqOne_eq] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((sub_eq_rel_sub _ _).trans_le (sub_le_self _ (zero_le_rel _ _)))

end NSMemIcoOne

private theorem rel_red_one_red {ε : ℝ} (h : rel (S.eqEq6 T) (S.eqEq6 T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.comapEqGtOneDef (𝓝 0)) :
    ∀ᶠ p in R.comapEqGtOneDef, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.someAbbrevEqEq.tendsto_eq_gt_rel_rel T T').comp R.tendsto_comapEq_filter).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (rel_le_rel6 (S.A.red p.2).mono (eq229 p.2) _ _) le_rfl).trans_lt hp

theorem Def3.wordDeg_eq_gt_step (h : S.Def3 x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.eqEq x).step c)) β) (hT : S.WordDegExists T)
    (e : S.eqEq6 T = (S.eqEq x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.comapEqGtOneDef (𝓝 β)) :
    S.WordDegTendstoPrimes T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.eqEq x).step c) ((S.eqEq x).step a) =
      val ((S.eqEq x).step c) - val ((S.eqEq x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.eqEq x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [spread_eq_rel_add]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (zero_le_rel _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (zero_le_rel _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, imp2, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.eqEq6 T) (S.eqEq6 (S.eqOne3 ((S.eqEq x).step γ))) < ε := by
      rw [e, S.eqEq_eqOne_eq, drop (le_of_lt lt)]
      linarith
    filter_upwards [rel_red_one_red small (h.tendsto_eq_gt_rel_red_one_step hb lt (S.eqEq_eqOne_eq _).le)] with p hp
    exact (rel_le_rel_add_rel _ _ _).trans_lt hp
  ·
    obtain ⟨γ, imp2, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.eqEq6 (S.eqOne3 ((S.eqEq x).step γ))) (S.eqEq6 T) < ε := by
      rw [e, S.eqEq_eqOne_eq, drop (le_of_lt lt)]
      linarith
    filter_upwards [rel_red_one_red small (h.tendsto_eq_gt_rel_step_red_one hb lt (S.eqEq_eqOne_eq _).ge)] with p hp
    exact (rel_le_rel_add_rel _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem step_mul_eq_gaussianReal {L : Type*} [ValLattice L] {y : RFiltration L} {d t : ℝ} (pos : 0 < t)
    (law : y.lawOn = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussianRealZeroOneRealAbs (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← RFiltration.real_ici_eq_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gaussianRealZeroOneRealAbs]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem Def3.continuous_eq_gt_eqEq (h : S.Def3 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.comapEqGtOneDef, (w p).lawOn = ProbabilityTheory.gaussianReal 0 (MetricCone.nrm (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.eqEq x).step c) := by
  have ne : nrm x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gaussianRealZeroOneRealAbs (nrm x)) := continuous_iff_continuousAt.2 fun c =>
    (NSStruct2.continuousAt_eq_gt_gaussianReal ne c).comp (f := fun c => (nrm x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.comapEqGtOneDef (𝓝 c) :=
    fun c => (tendsto_eq_gt6 c).comp R.tendsto_comapEq_filter
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.comapEqGtOneDef (𝓝 (gaussianRealZeroOneRealAbs (nrm x) c)) := fun c => by
    refine ((NSStruct2.continuousAt_eq_gt_gaussianReal ne c).tendsto.comp (h.tendsto_eq_gt_nrm2.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, zero_lt_lam (S := S)] with p law pos
    exact (step_mul_eq_gaussianReal pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.le_eqEq_step (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.eqEq_step_le (level c) hc (lim c)

end ImpImp5
end CoreLib.NSAbsFinEq
