module

public import Arithmetic.CoreLib.NSAbsFinEq.ConeActMulAction
import Arithmetic.CoreLib.NSAbsFinEq.TendstoFilterAtTop
import Arithmetic.CoreLib.NSAbsFinEq.DistCombOneDiv

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

namespace ConeActMulAction
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R)
private theorem zero_le_depth {𝔭 : fn3} (h6 : 𝔭.IsValid R) : 0 ≤ 𝔭.depth R := h6.2.1.tendsto_eq_gt_log_eq.2
theorem zero_le62 {𝔭 : fn3} (h6 : 𝔭.IsValid R) (z x : W.X) : 0 ≤ W.fn188 𝔭 z x := by
  rw [fn188, MetricSpaceZeroMulAction.inner__eq_inner_]
  exact sub_nonneg.2 (W.inner_Le 𝔭 z x h6)
theorem smul_eq12 {𝔭 : fn3} (h6 : 𝔭.IsValid R) (g : ProjectiveVarieties) (z x : W.X) : W.fn188 𝔭 (g • z) (g • x) = W.fn188 𝔭 z x := by
  rw [fn188, fn188, W.smulEqSmul2 𝔭 g x h6, W.smul3 𝔭 g z _ h6, W.inner_SmulEqInner_]
private theorem field_zero_eq_zero {𝔭 : fn3} (h6 : 𝔭.IsValid R) (p) : W.field5 𝔭 0 p = 0 := by
  rw [← MetricSpaceZeroMulAction.zero_smul' (0 : W.X), W.smulEq 𝔭 0 0 p h6, NNReal.coe_zero, zero_mul]
theorem sub12 {𝔭 : fn3} (h6 : 𝔭.IsValid R) (x : W.X) (p q) : W.field5 𝔭 x p - W.field5 𝔭 x q ≤ nrm x * dist p q := by
  simpa only [W.field_zero_eq_zero h6, sub_zero] using W.sub8 𝔭 x 0 p q h6
theorem field_sub_field_le {𝔭 : fn3} (h6 : 𝔭.IsValid R) (x y : W.X) (p) :
    W.field5 𝔭 x p - W.field5 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.eqZero 𝔭 _ h6, sub_zero] using W.sub8 𝔭 x y p (W.ν 𝔭 0) h6
theorem continuous_field {𝔭 : fn3} (h6 : 𝔭.IsValid R) : Continuous fun q : W.X × W.B 𝔭 => W.field5 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + nrm p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.field_sub_field_le h6 q.1 p.1 q.2
    have h₂ := W.field_sub_field_le h6 p.1 q.1 q.2
    have h₃ := W.sub12 h6 p.1 q.2 p.2
    have h₄ := W.sub12 h6 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + nrm p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem field_le_nrm_mul {𝔭 : fn3} (h6 : 𝔭.IsValid R) (x z : W.X) : W.field5 𝔭 x (W.ν 𝔭 z) ≤ nrm x * nrm z := by
  simpa only [W.eqZero 𝔭 x h6, sub_zero, W.distEq 𝔭 z h6] using W.sub12 h6 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem field_smul_eq_mul_nrm_pow {𝔭 : fn3} (h6 : 𝔭.IsValid R) (t : ℝ≥0) (x : W.X) : W.field5 𝔭 x (W.ν 𝔭 (t • x)) = t * nrm x ^ 2 := by
  refine le_antisymm ((W.field_le_nrm_mul h6 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.inner_Le 𝔭 x _ h6))
  · rw [MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm]
    ring
  · rw [MetricSpaceZeroMulAction.inner__smul_eq_mul2, MetricSpaceZeroMulAction.nrm_pow_eq]
theorem eq226 {𝔭 : fn3} (h6 : 𝔭.IsValid R) {x z : W.X} (hn : nrm x = nrm z)
    (h : nrm z ^ 2 ≤ W.field5 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.distPowLeDistPow 𝔭 x (W.ν 𝔭 z) h6
  rw [W.distEq 𝔭 z h6, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem mul_sub_mul {𝔭 : fn3} (h6 : 𝔭.IsValid R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.fn188 𝔭 z (t • x) - ς ^ 2 * (t * nrm z ^ 2 / 2) ≤ W.field5 𝔭 x (W.ν 𝔭 (t • x)) +
      W.field5 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.field5 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.field_le_nrm_mul h6 (x ⊞ ς • z) (t • x)
  have box : nrm (x ⊞ ς • z) ^ 2 = nrm x ^ 2 + ς ^ 2 * nrm z ^ 2 + 2 * (ς * inner_ x z) := by
    rw [MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.inner_BoxEq, ← MetricSpaceZeroMulAction.nrm_pow_eq, ← MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm, MetricSpaceZeroMulAction.inner__smul_eq_mul2,
      mul_pow]
  have mean : nrm (x ⊞ ς • z) * nrm x ≤ nrm x ^ 2 + ς * inner_ x z + ς ^ 2 * nrm z ^ 2 / 2 := by
    nlinarith [sq_nonneg (nrm (x ⊞ ς • z) - nrm x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm] at upper
  rw [W.field_smul_eq_mul_nrm_pow h6, W.smulEq 𝔭 ς z _ h6, fn188, MetricSpaceZeroMulAction.inner__smul_eq_inner_]
  linarith
theorem sum_depth_mul_smul {ι : Type} [Fintype ι] (𝔭 : ι → fn3) (h6 : ∀ a, (𝔭 a).IsValid R)
    (hd : Pairwise fun a a' => (𝔭 a).AbsFinEq R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.fn188 (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * nrm z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς x2 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h6 hd
  have h8 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.mul_sub_mul (h6 a) x z (t a) ς) (zero_le_depth (h6 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.fn188 (𝔭 a) z (t a • x) - ς ^ 2 * (t a * nrm z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.fn188 (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at h8
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h8
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem dist_eq_dist5 {𝔭 : fn3} (h6 : 𝔭.IsValid R) {S : Set W.X} (h : W.MemEqZeroDefFintypeImp 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.sub8 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h6
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have h8 := h y hy y hy
  unfold fn188 at hxx hxy hyx h8
  have hd := MetricSpaceZeroMulAction.dist_pow_eq_integral_pow x y
  have hc := MetricSpaceZeroMulAction.inner__eq_inner_ x y
  refine le_antisymm (W.distLeDist 𝔭 x y h6) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem one_div_ge_zero_smul_eq_mid {𝔭 : fn3} (h6 : 𝔭.IsValid R) {S : Set W.X} (h : W.MemEqZeroDefFintypeImp 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = Convexity.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := MetricSpaceZeroMulAction.fn50 x x y
  have right := MetricSpaceZeroMulAction.fn50 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine Convexity.eq_geodPt2 (by norm_num) ?_ ?_
  · rw [W.dist_eq_dist5 h6 h hx hm, W.dist_eq_dist5 h6 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.dist_eq_dist5 h6 h hm hy, W.dist_eq_dist5 h6 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem memEq {𝔭 : fn3} (h6 : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.MemEqZeroDefFintypeImp 𝔭 S := by
  intro x hx z hz
  have bound := W.sum_depth_mul_smul (fun _ : Unit => 𝔭) (fun _ => h6) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.zero_le62 h6 z x)
private theorem comb_one_div_ge {𝔭 : fn3} (h6 : 𝔭.IsValid R) {S : Set W.X} (h : W.MemEqZeroDefFintypeImp 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : CombImpGe W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = Convexity.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.smulEq2, c.add_eq_add]
  rw [eq]
  exact W.one_div_ge_zero_smul_eq_mid h6 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem dist_le2 {𝔭 : fn3} (h6 : 𝔭.IsValid R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.MemEqZeroDefFintypeImp 𝔭 S ∧ W.MemEqZeroDefFintypeImp 𝔭 S' ∧
      (∀ l, nrm (y l) ≤ N) ∧ Pairwise (fun l l' => inner_ (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombImpGe W.X _ Γ) (c' : CombImpGe W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, neImpImp, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have imp2 := NSDistCombOne.dist_comb_one_div c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using neImpImp)
  have distFrobIterInv := NSDistCombOne.dist_comb_one_div c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using neImpImp)
  have x2 := NSDistCombOne.dist_one_div_ge_zero_pow_smul (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.comb_one_div_ge h6 hS c hc) (W.comb_one_div_ge h6 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.add_eq_add, c'.add_eq_add, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.distLeDist 𝔭 _ _ h6).trans imp2) x2) ?_)
  rw [dist_comm]
  exact (W.distLeDist 𝔭 _ _ h6).trans distFrobIterInv
theorem dist_pow_le_mul_dist_mul_nrm {𝔭 : fn3} (h6 : 𝔭.IsValid R) (x' x'' ω : W.X) (h : inner_ x' ω ≤ inner_ x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * nrm ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.fn188 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have distFrobIterInv : dist p q' ≤ nrm ω + δ := by
    linarith [W.distLeDist 𝔭 x' (x' ⊞ ω) h6, MetricSpaceZeroMulAction.dist_le_nrm x' ω]
  have h8 : dist p q'' ≤ nrm ω + δ := by
    linarith [W.distLeDist 𝔭 x'' (x'' ⊞ ω) h6, MetricSpaceZeroMulAction.dist_le_nrm x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, inner_ x ω + nrm ω ^ 2 ≤ W.field5 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.inner__eq_inner_]
    exact (MetricSpaceZeroMulAction.inner_AddInner_ ω x ω).trans (W.inner_Le 𝔭 ω _ h6)
  have h9 : inner_ x' ω + nrm ω ^ 2 ≤ W.field5 𝔭 ω (Convexity.mid q' q'') := by
    refine le_trans ?_ (W.memIcc 𝔭 ω h6 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have field35 : nrm ω ^ 2 - dist p (Convexity.mid q' q'') ^ 2 ≤ 2 * W.fn188 𝔭 ω x' := by
    have subLe := W.sub12 h6 ω (Convexity.mid q' q'') p
    rw [dist_comm _ p] at subLe
    rw [fn188, ← hp]
    nlinarith [sq_nonneg (nrm ω - dist p (Convexity.mid q' q''))]
  have cn := Convexity.dist_mid_pow_le_dist_pow_add q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg distFrobIterInv 2
  have x2 := pow_le_pow_left₀ dist_nonneg h8 2
  linarith

end ConeActMulAction

end CoreLib.NSAbsFinEq
