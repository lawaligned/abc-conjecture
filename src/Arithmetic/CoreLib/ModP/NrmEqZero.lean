module

public import Arithmetic.CoreLib.ModP.CardSubPowMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSNeImpNe
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → bool2 M} {d m : ℝ} {φ w η : CurveReduction p M}

theorem inner__le_eqEq_sub {s : OnePoint K} {z z' : bool2 M} {ξ : CurveReduction p M}
    (h : dist z z' ^ 2 + nrm ξ ^ 2 ≤ 2 * (DefEqEq.eqEq3 s z' ξ - DefEqEq.eqEq3 s z ξ)) (η : CurveReduction p M) :
    inner_ ξ η ≤ DefEqEq.eqEq3 s z' η - DefEqEq.eqEq3 s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using DefEqEq.inner__sub_sqrt_dist ξ η s z z'

theorem sum_le_zero (h₀ : nrm (zero7 p N z₀) = 0) (hη : η.NeDefDefEq) : DefEqEq.sum3 N z₀ η ≤ 0 := by
  simpa [nrm_eq_zero_iff.1 h₀] using (leInner_zero2 p N z₀).le η hη

theorem sum_sub_sum_eq (N : Finset (OnePoint K)) (x y : OnePoint K → bool2 M) (η : CurveReduction p M) :
    DefEqEq.sum3 N x η - DefEqEq.sum3 N y η = ∑ v ∈ N, (DefEqEq.eqEq3 v (x v) η - DefEqEq.eqEq3 v (y v) η) := by
  rw [Finset.sum_sub_distrib, DefEqEq.sum3, DefEqEq.sum3]
  ring

theorem pow_sub_dist_mul (hw : FinNrmEq N y m w) {v} (fn94 : v ∈ N) (z : bool2 M) :
    m ^ 2 - dist (y v) z * m ≤ DefEqEq.eqEq3 v z w := by
  have := DefEqEq.eqEq_sub_eqEq_le_dist_mul w v (y v) z
  rw [hw.con v fn94, hw.norm] at this
  linarith
theorem mul_inner__le_eqEq (hw : FinNrmEq N y m w) {v} (fn94 : v ∈ N) (hn : nrm (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : CurveReduction p M) : θ * inner_ w η ≤ DefEqEq.eqEq3 v (θ • y v) η := by
  have h8 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := geZeroDist 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← nrm, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ pow_sub_dist_mul hw fn94 (θ • y v)) θ.coe_nonneg
  have h₂ := inner__le_eqEq_sub (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← nrm, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, hn, hw.norm, DefEqEq.eqEq_zero_eq_zero4, DefEqEq.eqEq_smul_eq_mul_eqEq]
    nlinarith) η
  rwa [inner__smul_eq_mul_inner_, DefEqEq.eqEq_zero_eq_zero4, sub_zero] at h₂

structure NrmEqZero (N : Finset (OnePoint K)) (z₀ x : OnePoint K → bool2 M) (d : ℝ) (φ : CurveReduction p M) : Prop where
  nrmZeroEq : nrm (zero7 p N z₀) = 0
  field35 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.NeDefDefEq
  norm : nrm φ = d
  deg : DefEqEq.sum3 N z₀ φ = 0
  slope : ∀ v ∈ N, DefEqEq.eqEq3 v (x v) φ - DefEqEq.eqEq3 v (z₀ v) φ = d ^ 2

theorem nrmEq (hN : 0 < N.card) (h₀ : nrm (zero7 p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : nrm (zero7 p N x) = N.card * d) : ∃ φ : CurveReduction p M, NrmEqZero N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := leInner_zero2 p N x
  set φ := (N.card : ℝ≥0)⁻¹ • zero7 p N x with hφ
  have fin : φ.NeDefDefEq := H.fin.smul _
  have norm : nrm φ = d := by
    rw [hφ, nrm_smul_eq_mul_nrm, hS]
    push_cast
    field_simp
  have top : DefEqEq.sum3 N x φ = N.card * d ^ 2 := by
    rw [hφ, DefEqEq.sum_smul_eq_mul, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, DefEqEq.eqEq3 v (x v) φ - DefEqEq.eqEq3 v (z₀ v) φ ≤ d ^ 2 := fun v fn94 => by
    simpa only [dist_comm (x v), hd v fn94, norm, ← pow_two] using DefEqEq.eqEq_sub_eqEq_le_dist_mul φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := sum_le_zero h₀ fin
  have diff := sum_sub_sum_eq N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace NrmEqZero
variable (h : NrmEqZero N z₀ x d φ)
include h

theorem fn201 {v} (fn94 : v ∈ N) (η : CurveReduction p M) : inner_ φ η ≤ DefEqEq.eqEq3 v (x v) η - DefEqEq.eqEq3 v (z₀ v) η :=
  inner__le_eqEq_sub (by rw [h.field35 v fn94, h.norm, h.slope v fn94, two_mul]) η

theorem zero_eq_gt_geodPt {θ : ℝ≥0} (hθ : θ ≤ 1) : zero7 p N (fun v => geodPt (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := leInner_zero2 p N fun v => geodPt (z₀ v) (x v) θ
  have norm := H.dist_le4 (leInner_zero2 p N z₀)
  rw [nrm_eq_zero_iff.1 h.nrmZeroEq, ← nrm, Finset.sum_congr rfl (g := fun _ => θ * d) fun v fn94 => by
    rw [dist_comm, dist_geodPt_eq_mul_dist _ _ mem, h.field35 v fn94], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := sum_sub_sum_eq N (fun v => geodPt (z₀ v) (x v) θ) z₀ φ
  have sumMemTheorem := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => DefEqEq.eqEq3 v (geodPt (z₀ v) (x v) θ) φ - DefEqEq.eqEq3 v (z₀ v) φ) fun v fn94 => by
      have := DefEqEq.memIcc_eqEq φ v (z₀ v) (x v) θ mem
      rw [← h.slope v fn94]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at sumMemTheorem
  refine (H.eq135 (h.fin.smul _) ?_).symm
  rw [DefEqEq.sum_smul_eq_mul, nrm_smul_eq_mul_nrm, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left sumMemTheorem (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (zero_le_nrm _) norm 2
  nlinarith

theorem pow_mul_pow_add_pow_sub_le (hN : 0 < N.card) (hw : FinNrmEq N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * inner_ w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (leInner_zero2 p N fun v => geodPt (z₀ v) (x v) θ).le w hw.fin
  rw [h.zero_eq_gt_geodPt hθ, inner__smul_eq_mul_inner_2, DefEqEq.sum3, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * DefEqEq.eqEq3 v (geodPt (z₀ v) (x v) θ) w) fun v fn94 => by
      have h₁ := mul_le_mul_of_nonneg_left (pow_sub_dist_mul hw fn94 (geodPt (z₀ v) (x v) θ)) hα.le
      have h₂ := dist_geodPt_pow_le_one_sub_mul (z₀ v) (x v) (y v) mem
      rw [hy v fn94, hr v fn94, h.field35 v fn94] at h₂
      nlinarith [sq_nonneg (dist (y v) (geodPt (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem mul_le11 (hN : 0 < N.card) (hw : FinNrmEq N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * inner_ w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * inner_ w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * inner_ w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.pow_mul_pow_add_pow_sub_le hN hw hα hk hy hr hθ.1 hθ.2
end NrmEqZero

theorem eqEq_add_eqEq_sub_le_inner_ {a b : OnePoint K} (hab : a ≠ b) (u u' : bool2 M) (hη : η.NeDefDefEq) (c : OnePoint K) :
    DefEqEq.eqEq3 a u η + DefEqEq.eqEq3 b u' η - η.fn179 ≤ inner_ (η.eq20 c) (u ⊞₂ u') := by
  simpa only [DefEqEq.eq556] using (eqEq_add_eqEq_sub p hab u u' hη).trans (DefEqEq.inner__le_inner_6 η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : NrmEqZero N (fun v => β • y v) x d φ) (hw : FinNrmEq N y m w)
  (hy : ∀ v ∈ N, nrm (y v) = m) (hx : ∀ v ∈ N, nrm (x v) ^ 2 = f) (ht : ∀ v ∈ N, inner_ (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_smul_eq_abs {v} (fn94 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := geZeroDist 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← nrm, hy v fn94] at this
include h hy hx ht
private theorem NrmEqZero.pow_eq_pow_mul {v} (fn94 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.field35 v fn94, dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_, hy v fn94, hx v fn94, ht v fn94]
  ring
include hw
private theorem NrmEqZero.one_sub_mul_sub {v} (fn94 : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * inner_ w φ := by
  have h₁ := h.mul_le11 (Finset.card_pos.2 ⟨v, fn94⟩) hw hα hk (fun v fn94 => dist_smul_eq_abs hy fn94) (r := m ^ 2 + f - 2 * t)
    fun v fn94 => by rw [dist_pow_eq_pow_add, hy v fn94, hx v fn94, ht v fn94]
  rw [sq_abs, h.pow_eq_pow_mul hy hx ht fn94] at h₁
  linarith

theorem NrmEqZero.one19 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ inner_ (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.one_sub_mul_sub hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have sum_eq_gt_prod : β * m ^ 2 - t ≤ inner_ w φ := le_of_mul_le_mul_left (by linarith) pos
  have h6 := pow_sub_dist_mul hw ha (β • y a)
  rw [dist_smul_eq_abs hy ha, abs] at h6
  have fn201 := h.fn201 ha w
  have two := eqEq_add_eqEq_sub_le_inner_ hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.eq20 hc (hy c hc)] at two
  rw [inner__eq_inner_] at fn201
  linarith

theorem NrmEqZero.aux33 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ inner_ (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have h6 : ∀ v ∈ N, β * m ^ 2 ≤ DefEqEq.eqEq3 v (β • y v) w := fun v fn94 => by
    simpa only [inner__eq_nrm_pow2, hw.norm] using mul_inner__le_eqEq hw fn94 (hy v fn94) hβ.le w
  have prod : inner_ w φ = t - β * m ^ 2 := by
    have low := h.one_sub_mul_sub hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.fn201 ha w
    have fib := DefEqEq.eqEq_le_inner_ w a (x a)
    rw [hw.eq20 ha (hy a ha), inner__eq_inner_, ht a ha] at fib
    rw [inner__eq_inner_] at up
    exact le_antisymm (by linarith [h6 a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.pow_eq_pow_mul hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.NeDefDefEq := h.fin.box (hw.fin.smul β)
  have norm : nrm Φ ^ 2 = f := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__eq_inner_, prod, h.norm, hw.norm, sq]
    ring
  have h8 : t ≤ inner_ w Φ := by
    have := inner__add_inner__inner_ w φ (β • w)
    rw [inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, hw.norm] at this
    linarith
  have h9 : f - β * t ≤ inner_ φ Φ := by
    have := inner__add_inner__inner_ φ φ (β • w)
    rw [inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, h.norm, inner__eq_inner_ φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * inner_ (x v) (Φ.eq20 v) = 2 * f - dist (x v) (Φ.eq20 v) ^ 2 := fun v fn94 => by
    rw [dist_pow_eq_pow_add, DefEqEq.nrm_eq_nrm14, norm, hx v fn94]
    ring
  have low : ∀ v ∈ N, f ≤ DefEqEq.eqEq3 v (x v) Φ := fun v fn94 => by
    linarith [h.fn201 fn94 Φ, mul_inner__le_eqEq hw fn94 (hy v fn94) hβ.le Φ, mul_le_mul_of_nonneg_left h8 β.coe_nonneg]
  have fib : Φ.eq20 c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, DefEqEq.eqEq_le_inner_ Φ c (x c)]
  have dg : Φ.fn179 ≤ 2 * t := by
    have h₁ := DefEqEq.sum_add_sum_le_sum N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum h6
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => DefEqEq.eqEq3 v (β • y v) Φ) (g := fun _ => β * t) fun v fn94 => by
      linarith [h.fn201 fn94 Φ, le v fn94, DefEqEq.eqEq_le_inner_ Φ v (x v), sq_nonneg (dist (x v) (Φ.eq20 v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, DefEqEq.sum_smul_eq_mul, DefEqEq.sum3, DefEqEq.sum3, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := mul_inner__le_eqEq hw ha (hy a ha) le_rfl Φ
  have two := eqEq_add_eqEq_sub_le_inner_ hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end CoreLib.ModP.NSNeImpNe
