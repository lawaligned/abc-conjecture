module

public import Arithmetic.CoreLib.NSAbsFinEq.FinIsValid

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux10
variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ}

noncomputable def divEqGt (W : FintypeDecidableEqImp R a b c) (d : FintypeDecidableEqImp.FintypeDecidableEqImpZeroLt R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.fn170 α = k} => d.Z α) fun p => top R.n 1 p.2

def aux12 (d : FintypeDecidableEqImp.FintypeDecidableEqImpZeroLt R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem fin_isValid_and_fin (W : FintypeDecidableEqImp R a b c) (d : FintypeDecidableEqImp.FintypeDecidableEqImpZeroLt R) {N : ℕ → ℕ} (hN : R.Exists2 (fn274 N))
    (h6 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (fn3.fin (u β)).IsValid R ∧ (fn3.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties, UltrafilterFilterLeAtTopImp.ExistsProjectiveVarietiesImp H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • divEqGt W d (l β))) ≤ mulSqrtMul R.n r * r * √W.toConeActMulAction.mulDefEqFieldSub := by
  obtain ⟨𝒢, x2, x3, x4⟩ := W.good (aux12 d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, x5⟩ := R.finset_subset_and_pairwise_eq_gt_disjoint 𝒢 x2 x3 N hN h6 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (x2 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, x6⟩ := aux464 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw x5 hcop hr ht
  have point := fun β => (hH.set_projectiveVarieties_eq β).elim fun G hG => (eq303 W.toConeActMulAction (𝔖 := aux12 d)
    (fun i => (hPs β i).trans (x2 i)) (fun P hP => x4 P (hP.mono fun i hi => hPs β i hi))
    (fin_isValid hw (x5 β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.zeroLt13 α⟩) (d.locAnd (l β)) hr G
    fun g hg α => x6 β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix imp2 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨fin_isValid hw (x5 β), UltrafilterFilterLeAtTopImp.eq521 (x5 β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, imp2⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem mul_inner__sub_nrm (W : ConeActMulAction R) {𝔭 : fn3} (h : 𝔭.IsValid R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (imp2 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * inner_ x ω - nrm x * e ≤ W.field5 𝔭 x p := by
  have h₁ := W.inner_Le 𝔭 x (r • ω) h
  have h₂ := W.sub12 h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left imp2 (dist_nonneg : 0 ≤ nrm x)
  rw [MetricSpaceZeroMulAction.inner__smul_eq_mul2] at h₁
  rw [dist_comm] at h₂
  linarith

theorem dist_zero_le_mul (W : ConeActMulAction R) {𝔭 : fn3} (h : 𝔭.IsValid R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (imp2 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * nrm ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.distEq 𝔭 _ h, MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm] at h₁
  linarith

theorem sub_mul_sum_nrm (W : FintypeDecidableEqImp R a b c) (d : FintypeDecidableEqImp.FintypeDecidableEqImpZeroLt R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.fn83 d x - v * (∑ k, nrm (divEqGt W d k)) * nrm x ≤ ∑ k, s k * inner_ x (divEqGt W d k) := by
  rw [FintypeDecidableEqImp.fn83, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (MetricSpaceZeroMulAction.abs_inner__abs_le_nrm_mul_nrm x (divEqGt W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold divEqGt at this ⊢
  linarith

theorem coprime_and_mul_le (W : FintypeDecidableEqImp R a b c) (d : FintypeDecidableEqImp.FintypeDecidableEqImpZeroLt R) {N : ℕ → ℕ} (hN : R.Exists2 (fn274 N))
    (h6 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (fn94 : 0 < v) :
    ∃ τ : W.toConeActMulAction.Struct24, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, nrm (divEqGt W d k) + mulSqrtMul R.n r * √W.toConeActMulAction.mulDefEqFieldSub) ∧
      ∀ x, W.fn83 d x - (v * ∑ k, nrm (divEqGt W d k) + (∑ k, d.t k) * (mulSqrtMul R.n r * √W.toConeActMulAction.mulDefEqFieldSub)) * nrm x ≤
        τ.mul2 x := by
  choose B hB hB' using fun k => mul_lt_and_le (d.zero_lt k) fn94
  obtain ⟨m, l, hl⟩ := aux131 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, field42, squarefree2, off, fixed, imp2⟩ := fin_isValid_and_fin W d hN h6 l (div_pos fn94 hr') hr fibre
  set e := mulSqrtMul R.n r * √W.toConeActMulAction.mulDefEqFieldSub with he
  have he0 : 0 ≤ e := by
    rw [he, mulSqrtMul]
    positivity
  have distFrobIterInv : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • divEqGt W d (l β))) ≤ r * e := fun β =>
    (imp2 β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have finDepthMul : ∀ β, (fn3.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, nrm (divEqGt W d k) + e) := fun β => by
    have h₁ := dist_zero_le_mul W.toConeActMulAction (ok β).1 _ _ (distFrobIterInv β)
    have h₂ : nrm (divEqGt W d (l β)) ≤ ∑ k, nrm (divEqGt W d k) :=
      Finset.single_le_sum (f := fun k => nrm (divEqGt W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) fn94.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => field42 i h, squarefree2, fixed, _, finDepthMul⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * inner_ x (divEqGt W d (l β)) - v * (e * nrm x) ≤ (fn3.fin (u β)).depth R * W.field5 _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (mul_inner__sub_nrm W.toConeActMulAction (ok β).1 x _ _ (distFrobIterInv β)) (div_pos fn94 hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * inner_ x (divEqGt W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := sub_mul_sum_nrm W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ nrm x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end CoreLib.NSAbsFinEq.NSAux10
