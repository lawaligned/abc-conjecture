module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoMulSqrtAtTopZero
public import Arithmetic.CoreLib.NSAbsFinEq.FilterLeEqGtAdd
import Arithmetic.CoreLib.NSAbsFinEq.CoprimeAndMulLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

private theorem and_le_and (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ mulSqrtMul n r ≤ 1 ∧ c * mulSqrtMul n r ≤ ε := by
  have h : Tendsto (fun r => c * mulSqrtMul n r) atTop (𝓝 0) := by simpa using (tendsto_mulSqrt_atTop_zero n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_mulSqrt_atTop_zero n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem zero_lt_and_mul (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem pow_div_mul_le {m v T : ℝ} (hm : 0 ≤ m) (fn94 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add fn94]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm fn94.le]
  gcongr

namespace FintypeDecidableEqImp
variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c)
set_option linter.unusedVariables false in
theorem filter_coprime_and_bound (hn : 0 < R.n) (d : FintypeDecidableEqImpZeroLt R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.Exists2 (fn274 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toConeActMulAction.Struct24, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.fn83 d x - ε * nrm x ≤ τ.mul2 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, nrm (NSAux10.divEqGt W d k)
  set s := √W.toConeActMulAction.mulDefEqFieldSub
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN x2 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := and_le_and R.n (T * s) (half_pos hε)
  obtain ⟨v, fn94, hv₁, hv₂⟩ := zero_lt_and_mul M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, finDepthMul, mul2⟩ := NSAux10.coprime_and_mul_le W d hN x2 hr fn94
  have h6 : τ.𝔞 ≤ v * (M + s) := by
    rw [finDepthMul]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (mul2 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [ConeActMulAction.Struct24.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact pow_div_mul_le τ.m.cast_nonneg fn94 count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem le177 (hn : 0 < R.n) (d : FintypeDecidableEqImpZeroLt R) (x : W.X) : W.fn83 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filter_coprime_and_bound hn d
  have hx : 0 ≤ nrm x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, mul2⟩ := hC 1 (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (fun _ => one_pos) (δ / (2 * nrm x + 1)) (by positivity)
  have small : δ / (2 * nrm x + 1) * (2 * nrm x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.structSubAdd τ x, mul2 x, mul_le_mul_of_nonneg_right bound hx]

theorem sum_mul_inner__one (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.Pred45 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.fn65 (z α)) (hu : R.ImpOneLe Z t) (x : W.X) :
    ∑ α, t α * inner_ x (W.toConeActMulAction.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have locAnd : ∀ k : {α // 0 < t α}, R.LocAndFilterLe (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UltrafilterFilterLeAtTopImp.LocAndFilterLe.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : FintypeDecidableEqImpZeroLt R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, fn170 := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, zero_lt := fun k => k.2, locAnd := locAnd
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      zeroLt13 := fun α => α.2.trans_le (ht α).2
      isUniform := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.le177 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toConeActMulAction.comp_eq_gt_one (ConeActMulAction.fn2.aux433 (locAnd k)) (e k)]
  rfl

theorem eq_sum_totalOf_eq (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, totalOf R.n W.κ (fun j => w (α, j)) * R.fn65 (z α) := by
  refine le_antisymm (W.toConeActMulAction.le_sum_totalOf_eq h.pred16 h.eqGt33 w) (le_trans (le_of_eq ?_)
    (W.sum_mul_inner__one hn h.pred16 (fun α => ⟨(h.2.1 α).zero_le_and_lt3.1, le_rfl⟩) h.eq39 _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toConeActMulAction.inner__one_eq_totalOf (ConeActMulAction.fn2.aux433 h), mul_comm]

theorem fintypeImp_univ (hn : 0 < R.n) {𝔭 : fn3} (h : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) : W.toConeActMulAction.FintypeImpMem 𝔭 Set.univ := by
  intro σ _ Z z eqGt5 _
  have eq37 := ConeActMulAction.fn2.aux433 eqGt5
  refine W.toConeActMulAction.memEq h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toConeActMulAction.smul_eq_smul10 eq37, ← W.toConeActMulAction.add_eq7 eq37, W.eq_sum_totalOf_eq hn eqGt5, W.eq_sum_totalOf_eq hn eqGt5, W.eq_sum_totalOf_eq hn eqGt5,
    ← Finset.sum_add_distrib]
  simp only [totalOf, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end FintypeDecidableEqImp

end CoreLib.NSAbsFinEq
