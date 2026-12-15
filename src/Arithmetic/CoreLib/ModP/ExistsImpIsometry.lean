module

public import Arithmetic.CoreLib.ModP.FintypeSubApp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [Convexity X] [MetricSpace Y] [MetricCone Y] [Convexity Y]
def ExistsImpIsometry (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def eq16 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (absZeroEq7 x)
def absZeroEq14 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => absZeroEq14 x n ⊞₂ x n
theorem absZero_eq_aux (x : ℕ → X) (n : ℕ) : absZeroEq14 x n = aux14 x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [absZeroEq14, aux14, ih]
theorem absZero_add_one_eq (x : ℕ → X) (n : ℕ) : absZeroEq14 x (n + 1) = ((n : ℝ≥0) + 1) • absZeroEq7 x n := by
  rw [absZero_eq_ge_zero_add_one_inv, absZero_eq_aux, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_mem_range_inner_ (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, inner_ (x i) ξ ≤ inner_ (absZeroEq14 x n) ξ := by
  simpa only [absZero_eq_aux, inner__eq_inner_ ξ] using sum_mem_range_inner__le_inner__aux ξ x n
variable {x : ℕ → X}

private structure Dist_eqDistEq (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [Convexity X] in
private theorem zero_eq_zero20 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [Convexity X] in
theorem ExistsImpIsometry.nrm_eq_nrm (h : ExistsImpIsometry x) (i : ℕ) : nrm (x i) = nrm (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [nrm, nrm, ← hf.dist_eq (x 0), hx, zero_eq_zero20 hs, Equiv.swap_apply_left]

omit [MetricCone X] [Convexity X] in
private theorem dist_eq_dist {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def inclOf (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; structureEqMemDecidableEq (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_mem_range_add_one_div_add (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem ExistsImpIsometry.dist_inclOf_eq_dist (h : ExistsImpIsometry x) {n i : ℕ} (hi : i ≤ n) :
    dist (inclOf x n) (x i) = dist (inclOf x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine dist_eq_dist hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [inclOf, structureEq_eq_structureEq_eq_gt _ _ _ pos (sum_mem_range_add_one_div_add n) hf]
  simp only [hx]
  refine structureEq_eq_gt_eq_gt_eq_structureEq _ _ _ pos (sum_mem_range_add_one_div_add n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem ExistsImpIsometry.dist_inclOf_pow_add_dist_inclOf_zero (h : ExistsImpIsometry x) (n : ℕ) (y : X) : dist y (inclOf x n) ^ 2 + dist (inclOf x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (inclOf x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (inclOf x n) (x i) ^ 2 ≤ _ :=
    dist_structureEq_pow_add_sum_mem_mul _ _ x (fun _ _ => by positivity) (sum_mem_range_add_one_div_add n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.dist_inclOf_eq_dist (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, sum_mem_range_add_one_div_add, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem ExistsImpIsometry.dist_inclOf_pow_add (h : ExistsImpIsometry x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (inclOf x n) ^ 2 + dist (inclOf x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.dist_inclOf_pow_add_dist_inclOf_zero n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, sum_mem_range_add_one_div_add, one_mul] at var

private theorem ExistsImpIsometry.cauchySeq_inclOf (h : ExistsImpIsometry x) : CauchySeq (inclOf x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (inclOf x m) (inclOf x n) ^ 2 + dist (inclOf x n) (x 0) ^ 2 ≤ dist (inclOf x m) (x 0) ^ 2 :=
    fun hnm => h.dist_inclOf_pow_add _ fun i hi => h.dist_inclOf_eq_dist (hi.trans hnm)
  have mono : Monotone fun n => dist (inclOf x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (inclOf x m) (inclOf x n))]
  have bdd : BddAbove (Set.range fun n => dist (inclOf x n) (x 0) ^ 2) := by
    refine ⟨nrm (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.dist_inclOf_pow_add n (y := 0) fun i _ => (dist_comm _ _).trans (h.nrm_eq_nrm i)
    linarith [sq_nonneg (dist 0 (inclOf x n))]
  have h6 := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at h6 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h6 (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem ExistsImpIsometry.aux285 (h : ExistsImpIsometry x) : ∃ p, Dist_eqDistEq x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchySeq_inclOf
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.dist_inclOf_eq_dist hn
  · have subSub : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (subSub.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.dist_inclOf_pow_add_dist_inclOf_zero n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [MetricCone X] [Convexity X] in
private theorem Dist_eqDistEq.eq232 {p y : X} (hp : Dist_eqDistEq x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [MetricCone X] [Convexity X] in
private theorem Dist_eqDistEq.eq407 {p : X} (hp : Dist_eqDistEq x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.eq232 ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem swap_eq2 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [Convexity X] in
private theorem Dist_eqDistEq.dist_pow_add_dist {p y : X} (hp : Dist_eqDistEq x p) (h : ExistsImpIsometry x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (dist_eq_dist hf hx (hj f hf hs hx)).le

private theorem Dist_eqDistEq.dist_absZero_pow_le_dist_zero_pow {p : X} (hp : Dist_eqDistEq x p) (h : ExistsImpIsometry x) (n : ℕ) :
    dist (absZeroEq7 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_absZero_pow_le n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.dist_pow_add_dist h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [absZero_eq_absZero_eq hf]
  refine dist_absZero_le i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem Dist_eqDistEq.tendsto6 {p : X} (hp : Dist_eqDistEq x p) (h : ExistsImpIsometry x) : Tendsto (absZeroEq7 x) atTop (𝓝 p) := by
  have mulSubOne2 : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.dist_absZero_pow_le_dist_zero_pow h n)) mulSubOne2)

private theorem ExistsImpIsometry.distEq2 (h : ExistsImpIsometry x) : Dist_eqDistEq x (eq16 x) := by
  obtain ⟨p, hp⟩ := h.aux285
  rwa [eq16, (hp.tendsto6 h).limUnder_eq]

theorem ExistsImpIsometry.dist_absZero_pow_le_dist_zero_pow (h : ExistsImpIsometry x) (n : ℕ) :
    dist (absZeroEq7 x n) (eq16 x) ^ 2 ≤ dist (x 0) (eq16 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.distEq2.dist_absZero_pow_le_dist_zero_pow h n
theorem ExistsImpIsometry.tendsto6 (h : ExistsImpIsometry x) : Tendsto (absZeroEq7 x) atTop (𝓝 (eq16 x)) := h.distEq2.tendsto6 h
theorem ExistsImpIsometry.eq451 (h : ExistsImpIsometry x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (eq16 x) = eq16 x := h.distEq2.eq407 hf hx
theorem ExistsImpIsometry.eq510 (h : ExistsImpIsometry x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (eq16 x) = eq16 x :=
  h.eq451 hf ((swap_eq2 i j).mono fun n hn => by rw [hx, hn])
theorem ExistsImpIsometry.inner__eq_nrm_pow (h : ExistsImpIsometry x) (i : ℕ) : inner_ (x i) (eq16 x) = nrm (eq16 x) ^ 2 := by
  have fn201 : ∀ t : ℝ≥0, dist (t • eq16 x) (eq16 x) ^ 2 + dist (eq16 x) (x i) ^ 2 ≤ dist (t • eq16 x) (x i) ^ 2 := fun t =>
    h.distEq2.dist_pow_add_dist h (.of_forall fun j f hf hs hx => by rw [hs, h.eq510 hf hx])
  have h₀ := fn201 0
  have h₂ := fn201 2
  simp only [dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_, inner__eq_nrm_pow2, inner__eq_inner_ (eq16 x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem ExistsImpIsometry.dist_pow_eq_nrm (h : ExistsImpIsometry x) (i : ℕ) : dist (x i) (eq16 x) ^ 2 = nrm (x 0) ^ 2 - nrm (eq16 x) ^ 2 := by
  rw [dist_pow_eq_pow_add, h.inner__eq_nrm_pow, h.nrm_eq_nrm]; ring
theorem ExistsImpIsometry.nrm_le_nrm_zero (h : ExistsImpIsometry x) : nrm (eq16 x) ≤ nrm (x 0) :=
  le_of_sq_le_sq (by linarith [h.dist_pow_eq_nrm 0, sq_nonneg (dist (x 0) (eq16 x))]) (zero_le_nrm _)
theorem ExistsImpIsometry.mem52 (h : ExistsImpIsometry x) {C : Set X} (hC : IsClosedConvex C) (hx : ∀ᶠ i in atTop, x i ∈ C) : eq16 x ∈ C := by
  have : proj C (eq16 x) = eq16 x := by
    refine h.distEq2.eq232 (hx.mono fun i hi => ?_)
    have := (lipschitzWith_one_proj hC).dist_le_mul (eq16 x) (x i)
    rwa [proj_eq3 hC hi, NNReal.coe_one, one_mul, h.distEq2.dist_eq] at this
  exact this ▸ proj_mem hC _
theorem isClosedConvex_abs_le_inner_ {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ inner_ z ξ) : IsClosedConvex {z | t ≤ inner_ z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_eq_gt_inner__one.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := memIcc_inner_ ξ y z s hs
  simp only [Set.mem_ofPred_eq, inner__eq_inner_ _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem ExistsImpIsometry.le_inner_4 (h : ExistsImpIsometry x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ inner_ (x i) ξ) : t ≤ inner_ (eq16 x) ξ :=
  h.mem52 (isClosedConvex_abs_le_inner_ (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem ExistsImpIsometry.existsImp_comp_and_comp (h : ExistsImpIsometry x) (ι : ℕ ↪ ℕ) : ExistsImpIsometry (x ∘ ι) ∧ eq16 (x ∘ ι) = eq16 x := by
  have h' : ExistsImpIsometry (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (eq16 (x ∘ ι)) (x i) = dist (eq16 (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine dist_eq_dist hf hx (h'.eq451 hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (swap_eq2 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.distEq2.eq232 (.of_forall fun i => ?_)⟩
  have := h'.distEq2.var (eq16 x) _ (.of_forall fun k => (h.distEq2.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem ExistsImpIsometry.eq_comp2 (h : ExistsImpIsometry x) {f : X → Y} (hf : Isometry f) : f (eq16 x) = eq16 (f ∘ x) := by
  have lim : Tendsto (absZeroEq7 (f ∘ x)) atTop (𝓝 (f (eq16 x))) :=
    ((hf.continuous.tendsto _).comp h.tendsto6).congr fun n => absZero_eq_absZero_eq hf x n
  exact lim.limUnder_eq.symm
theorem le_zero9 {ξ : X} {C t : ℝ} (h : ∀ n, nrm (absZeroEq14 x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ inner_ (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * nrm ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have le24 : C * nrm ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ nrm (absZeroEq14 x n) * nrm ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((sum_mem_range_inner_ x n ξ).trans ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (nrm ξ))
  nlinarith [mul_lt_mul_of_pos_left le24 n0]

private theorem ExistsImpIsometry.existsImp_eq_gt_smul (h : ExistsImpIsometry x) (r : ℝ≥0) :
    ExistsImpIsometry (fun i => r • eq16 x ⊞₂ x i) ∧ eq16 (fun i => r • eq16 x ⊞₂ x i) = (r + 1) • eq16 x := by
  have h' : ExistsImpIsometry fun i => r • eq16 x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [eq312 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.eq510 hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = eq16 fun i => r • eq16 x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← smul_eq_add_smul5, one_smul]
  have imp2 : ∀ i, dist q (r • eq16 x ⊞₂ x i) ≤ dist (eq16 x) (x 0) := fun i => by
    have := h'.distEq2.var ((r + 1) • eq16 x) (dist (eq16 x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.distEq2.dist_eq k] using dist_dist2 (r • eq16 x) (eq16 x) (r • eq16 x) (x k))
    rw [← h'.distEq2.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = eq16 x := by
    refine h.distEq2.eq232 (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := dist_dist2 (r • eq16 x) (x i) (r • x i) (x i)
    rw [dist_self, MetricCone.dist_smul_eq_mul_dist, h.distEq2.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • eq16 x ⊞₂ x i) ((r + 1) • x i)
    rw [← MetricCone.dist_smul_eq_mul_dist, smul_inv_smul₀ ne]
    push_cast
    linarith [imp2 i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem inner__smul_eq_mul_nrm_pow_add (b y : X) (r : ℝ≥0) : inner_ b (r • b ⊞₂ y) = r * nrm b ^ 2 + inner_ b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : inner_ (r • b) (r • b ⊞₂ y) = nrm (r • b) ^ 2 + inner_ (r • b) y := by
    rw [inner_, nrm_pow_eq_nrm_pow_add_nrm, dist_eq_nrm2]; ring
  rw [inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_, nrm_smul_eq_mul_nrm] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem ExistsImpIsometry.nrm_pow_add_nrm (h : ExistsImpIsometry x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    nrm (x n) ^ 2 + nrm y ^ 2 - 2 * inner_ y (eq16 x) ≤ dist (r • eq16 x ⊞₂ x n) (r • eq16 x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.existsImp_eq_gt_smul r
  have le : inner_ (r • eq16 x ⊞₂ x n) (r • eq16 x ⊞₂ y) ≤ inner_ ((r + 1) • eq16 x) (r • eq16 x ⊞₂ y) := by
    refine e ▸ h'.le_inner_4 (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • eq16 x ⊞₂ z) = r • eq16 x ⊞₂ f z := fun z => by
      rw [eq312 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.eq510 hf hx]
    rw [← inner__eq_inner_7 hf (zero_eq_zero20 hs) (r • eq16 x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [inner__smul_eq_mul_inner_, inner__smul_eq_mul_nrm_pow_add] at le
  rw [dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_, nrm_smul_eq_mul_nrm, inner__eq_inner_ _ (x n), h.inner__eq_nrm_pow, inner__eq_inner_ y]
  push_cast at le
  linarith

omit [MetricCone X] [MetricCone Y] in
private theorem dist_mid_pow_le {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have fn230 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, dist_geodPt_eq_mul_dist u v fn230] at h₁
  rw [NNReal.coe_one, one_mul, mid, dist_geodPt_eq_one_sub_mul_dist u v fn230] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := dist_mid_pow_le_dist_pow_add (c u) (c v) (c (geodPt u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section Struct39
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : Struct39 n n' y) (hz : Struct39 n n' z)
include o hy
private theorem struct_smul (a : ℝ≥0) : Struct39 n n' (y ⊞₂ a • n) := hy.box o ((struct50 o).smul a)
private theorem smul_add_smul_eq_smul (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (eq70 _ _).trans o
  rw [← (Struct39.smul_eq_add_smul_and_add_smul o' (struct_smul o hy a).symm a t).1, Struct39.aux340 (smul_zero2 o a) (hy.smul8 a)]
include hz
private theorem smul_eq_add_smul9 (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← Struct39.eq520 (smul_zero2 o t) ((struct_smul o hy a).smul8 t) (hz.smul8 t), eq70 _ z,
    ← Struct39.eq520 (smul_zero2 o a) (hz.smul8 a) (hy.smul8 a), eq70 z, (Struct39.smul_eq_add_smul_and_add_smul o (hy.box o hz) a t).1]
end Struct39

private structure OneZero (c : X → Y) (b : X) (b' : Y) : Prop where
  subLe : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  nrm_eq_nrm : ∀ y, nrm (c y) = nrm y
  opposite2 : c b ⊞₂ b' = 0
  par : ∀ y, Struct39 (c b) b' (c y)
  inner__eq : ∀ y, inner_ (c y) (c b) = inner_ y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace OneZero
variable {c : X → Y} {b : X} {b' : Y}
private theorem aux482 (hc : OneZero c b b') : b' ⊞₂ c b = 0 := (eq70 _ _).trans hc.opposite2
private theorem smul_eq_smul24 (hc : OneZero c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [eq312 hc.subLe hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, hc.nrm_eq_nrm, hc.nrm_eq_nrm, hc.smul, inner__smul_eq_mul_inner_2,
    inner__smul_eq_mul_inner_2, hc.inner__eq]
private theorem tendsto_eq_gt_atTop6 (hc : OneZero c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := dist_mid_pow_le hc.subLe (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.smul_eq_smul24, hc.smul_eq_smul24, Struct39.dist_dist2 (smul_zero2 hc.opposite2 r) ((hc.par y).smul8 r) ((hc.par z).smul8 r)]
    at this
  rw [← smul_eq_add_smul9 hc.opposite2 (hc.par y) (hc.par z), eq70 _ y, eq70 _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, MetricCone.dist_smul_eq_mul_dist, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem mem_closure_abs_exists_mem_exists_ge (hc : OneZero c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (fn94 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := MetricCone.box) continuous_eq_gt_one hu fn94 ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendsto_eq_gt_atTop6 y z))
    rw [smul_eq_add_smul9 hc.aux482 (hc.par y).symm (hc.par z).symm,
      ← smul_add_smul_eq_smul hc.opposite2 ((hc.par y).box hc.opposite2 (hc.par z)) (r + r)]
    exact (dist_dist2 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end OneZero

private theorem ExistsImpIsometry.inner__absZero_eq_gt (h : ExistsImpIsometry x) {c : X → Y} {b' : Y} (hc : OneZero c (eq16 x) b') (n : ℕ) :
    inner_ (absZeroEq14 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (eq16 x) = eq16 x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have fn201 : ∀ r : ℝ≥0, r • eq16 x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [eq312 hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, absZeroEq14 (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, fn201 0, 0, by rw [hc.smul]; simp [absZeroEq14]⟩
    | succ m ih =>
      exact hc.mem_closure_abs_exists_mem_exists_ge fn201 box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | inner_ w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (continuous_eq_gt_inner__one.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : nrm (x n) ^ 2 + nrm y ^ 2 - 2 * inner_ y (eq16 x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.nrm_pow_add_nrm ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.eq510 hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : Struct39 b' (c (eq16 x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.aux482 (struct50 hc.aux482)
  have level : inner_ (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [Struct39, hc.inner__eq, h.inner__eq_nrm_pow] at h₁
    rw [inner__eq_inner_, Struct39.inner__eq_inner__add_inner_2 hc.aux482 (hc.par _).symm (struct50 hc.aux482), inner__eq_nrm_pow2, (nrm_eq_nrm_and hc.opposite2).1, hc.nrm_eq_nrm,
      inner__eq_inner_]
    linarith
  have h₂ := hc.par y
  rw [Struct39, hc.inner__eq] at h₂
  rw [dist_pow_eq_pow_add, hc.nrm_eq_nrm, hc.nrm_eq_nrm, inner__eq_inner_ (c _)] at var
  rw [Set.mem_ofPred_eq, inner__eq_inner_, Struct39.inner__add_inner__inner_ (smul_zero2 hc.aux482 t) ((hc.par y).symm.smul8 t) (next.smul8 t),
    inner__smul_eq_mul_inner_2, level, inner__eq_inner_, Struct39.inner__add_inner__inner_ hc.aux482 (hc.par _).symm (hc.par y).symm]
  linarith

private theorem ExistsImpIsometry.nrm_absZero_eq_gt (h : ExistsImpIsometry x) {c : X → Y} {b' : Y} (hc : OneZero c (eq16 x) b') (n : ℕ) :
    nrm (absZeroEq14 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (eq16 x) ^ 2 := by
  induction n with
  | zero => simp [absZeroEq14]
  | succ n ih =>
    have one : nrm (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (eq16 x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [Struct39, hc.inner__eq, h.inner__eq_nrm_pow] at h₁
      rw [nrm_pow_eq_nrm_pow_add_nrm, (nrm_eq_nrm_and hc.opposite2).1, hc.nrm_eq_nrm, hc.nrm_eq_nrm, h.nrm_eq_nrm, h.dist_pow_eq_nrm]
      linarith
    rw [absZeroEq14, nrm_pow_eq_nrm_pow_add_nrm, one]
    push_cast
    linarith [h.inner__absZero_eq_gt hc n]
end Cone
variable {K : Type} [Field K] {M N : FinSystem.{0} K}
theorem isClosedConvex_abs_pred {n n' : M.F} (h : RFiltration.Opposite n n') : IsClosedConvex {z | RFiltration.Pred64 n n' z} := by
  simpa only [h.eq_pred_iff, Struct39] using isClosedConvex_abs_struct h
theorem isClosedConvex_abs_zero_le (u : M.F) : IsClosedConvex {z | 0 ≤ inner_ z u} := isClosedConvex_abs_le_inner_ ⟨0, (inner__zero_eq_zero4 u).ge⟩
theorem ExistsImpIsometry.nrm_absZero_eq_gt_unit_pow_le {H : ℕ → M.F} (h : ExistsImpIsometry H) {c : FinSystem.FintypeSubImp M N} {b' : N.F} (hc : FinSystem.OppositeInner_Eq c (eq16 H) b')
    (n : ℕ) : nrm (absZeroEq14 (fun i => c.unit2 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (eq16 H) ^ 2 :=
  h.nrm_absZero_eq_gt ⟨lipschitzWith_one_unit2 c, unit_smul_eq_smul3 c, nrm_unit_eq_nrm3 c, hc.opposite2, fun y => (hc.opposite2.eq_pred_iff _).1 (hc.pred5 y),
    hc.inner__eq, hc.dist_eq⟩ n

end CoreLib.ModP
