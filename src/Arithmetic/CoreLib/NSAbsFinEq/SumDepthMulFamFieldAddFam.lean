module

public import Arithmetic.CoreLib.NSAbsFinEq.MemIffMemPrimeFactors
import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib
open MetricCone

theorem DegreeFn.addSub_le_add_sub {A : GlobalSystem} (d : DegreeFn A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).fn269 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : ProjLine.IntegralIn y ρ) (hz : ProjLine.IntegralIn z ρ) :
    d.addSubSum y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := stepEq_one_iff_integralIn.2 hy
  have impPolynomialMvPolynomial2 := stepEq_one_iff_integralIn.2 hz
  have part := (d.summable_primes_eq_gt_log_mul_along one_pos r3 r4 my impPolynomialMvPolynomial2).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (GlobalSystem.zero_le_along ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.add_sub_along_le one_pos r3 r4 my impPolynomialMvPolynomial2 ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace NSAbsFinEq

def fn3.fn268 : fn3 → ℕ → Finset Nat.Primes
  | .fin u, i => ImpImp5.fn191 (u i)
  | .inf _, _ => ∅
def fn3.absFinEq : fn3 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem fn3.AbsFinEq.disjoint5 {R : UltrafilterFilterLeAtTopImp} : ∀ {𝔭 𝔮 : fn3}, 𝔭.AbsFinEq R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.fn268 i) (𝔮.fn268 i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (ImpImp5.mem_iff_mem_primeFactors.1 h₁) (ImpImp5.mem_iff_mem_primeFactors.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

theorem tendsto_eq_gt_sum_of_isValid : ∀ {𝔭 : fn3}, 𝔭.IsValid R → ∀ p : (S.fam 𝔭).B, ∃ n : S.impDefSumMem,
    (∀ i ℓ, (S.A.pl ℓ).fn269 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.Struct41 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.fn268 i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.absFinEq * (𝔭.depth R * (S.fam 𝔭).field5 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.surjExists_fam_fin_pointOf h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [fn3.absFinEq, one_mul]
    exact S.tendsto_eq_gt_div8 h ((S.surjExists_fam_fin_pointOf h).structOneImpEqZeroImp x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => PosPath.o, fun _ ℓ => (S.A.pl ℓ).eq_zero109, fun x y _ => by simp [fn3.fn268, fn3.absFinEq]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem zero_le6 (hy : S.Struct41 y x.1) (hy' : S.Struct41 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, ProjLine.IntegralIn (y i) (c * S.lam i)) (integralIn2 : ∀ i, ProjLine.IntegralIn (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.addSubSum (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendsto_filter_atTop
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.one_le_lam_and] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (stepEq_one_iff_integralIn.2 (int i))
    (stepEq_one_iff_integralIn.2 (integralIn2 i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have mul_mul_add := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem depth_mul_fam_field {𝔭 : fn3} (h : 𝔭.IsValid R) {u} (hu : 𝔭 = .inf u) (p : (S.fam 𝔭).B)
    (hy : S.Struct41 y x.1) (hy' : S.Struct41 y' z.1)
    (int : ∀ i, ProjLine.IntegralIn (y i) (c * S.lam i)) (integralIn2 : ∀ i, ProjLine.IntegralIn (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.addSubSum (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.fam 𝔭).field5 x p + (S.fam 𝔭).field5 z p - (S.fam 𝔭).field5 (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' x2 => ?_
  have ev := (S.tendsto_eq_gt_div_lam_pow_mul h hd he).eventually_lt_const x2
  subst hu
  have col := (S.impGe_fam_inf h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.zero_lt_log2, S.one_le_lam_and] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, integralIn2 i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sum_le_add_sum {ι : Type} [Fintype ι] {𝔭 : ι → fn3} (hd : Pairwise fun a a' => (𝔭 a).AbsFinEq R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).absFinEq * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, fn3.absFinEq, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').AbsFinEq R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [fn3.absFinEq, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [fn3.absFinEq, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → fn3} (h : ∀ a, (𝔭 a).IsValid R)
  (hd : Pairwise fun a a' => (𝔭 a).AbsFinEq R (𝔭 a')) (p : ∀ a, (S.fam (𝔭 a)).B)
include h hd

theorem sum_depth_mul_fam {a₀ : ℝ≥0} (hx : x ∈ S.fn189 a₀) (hz : z ∈ S.fn189 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.fam _).field5 x (p a) + (S.fam _).field5 z (p a) - (S.fam _).field5 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := struct_one_and_eq_and_integralIn_mul hx hc
  obtain ⟨y', hy', ht', integralIn2⟩ := struct_one_and_eq_and_integralIn_mul hz hc
  have hw : S.Struct41 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n fn269 lim using fun a => S.tendsto_eq_gt_sum_of_isValid (h a) (p a)
  have field101 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).fn268 i) ((𝔭 a').fn268 i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).disjoint5
  have hE := field101.mono fun i hi =>
    S.d.addSub_le_add_sub hi (fun a => n a i) (fun a => fn269 a i) (hy.1.fin i) (hy'.1.fin i) (int i) (integralIn2 i)
  have he := ((((And2.tendsto_eq_gt_div7 hy.1).1.add (And2.tendsto_eq_gt_div7 hy'.1).1).sub (And2.tendsto_eq_gt_div7 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sum_le_add_sum hd _ (zero_le6 hy hy' (Nat.le_add_left _ _) int integralIn2 hE he)
    fun a u ha => depth_mul_fam_field (h a) ha (p a) hy hy' int integralIn2 hE he
  linarith [S.le167 hw]

theorem sum_depth_mul_fam_field_add_fam (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.fam _).field5 x (p a) + (S.fam _).field5 z (p a) - (S.fam _).field5 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.aux11 A x ⊞ S.aux11 A z) atTop (𝓝 (x ⊞ z)) :=
    (MetricSpaceZeroMulAction.continuous_eq_gt_one.tendsto (x, z)).comp (f := fun A => (S.aux11 A x, S.aux11 A z))
      ((S.tendstoEqGtAtTop x).prodMk_nhds (S.tendstoEqGtAtTop z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.field133 (h a)).tendsto_eq_gt10 (S.tendstoEqGtAtTop x) (tendsto_const_nhds (x := p a))).add
      ((S.field133 (h a)).tendsto_eq_gt10 (S.tendstoEqGtAtTop z) (tendsto_const_nhds (x := p a)))).sub
      ((S.field133 (h a)).tendsto_eq_gt10 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuous _ r hr)] with A hA
  linarith [sum_depth_mul_fam h hd p (aux_mem_mul A x) (aux_mem_mul A z), S.le4 A x, S.le4 A z]

end ImpImp5
end NSAbsFinEq
end CoreLib
