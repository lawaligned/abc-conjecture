module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtSumPrimesLogMul
import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtNrm
import Arithmetic.CoreLib.NSMemAnd.RelInclOfWindow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone ModularVal

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.ImpImp2}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' arg6 : S.A.M.Sub Unit}

private theorem log_mul_eq_sum_mem_log_mul (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ fn191 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem sum_log_mul_le_sum {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem zero_le_mul_factorization2 (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem zero_le_sumMem4 : 0 ≤ S.sumMemLogMulRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem mul26 (hφ : 0 ≤ φ) : S.sumMemLogMulRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_mul_eq_sum_mem_log_mul]
  exact sum_log_mul_le_sum fun ℓ => NSMemAnd.relIncl_le_mul_rel ℓ (zero_le_mul_factorization2 hφ ℓ) U U'

theorem sumMem_le_sumMem_add_sumMem (hφ : 0 ≤ φ) : S.sumMemLogMulRel m φ U arg6 ≤ S.sumMemLogMulRel m φ U U' + S.sumMemLogMulRel m φ U' arg6 := by
  simp only [sumMemLogMulRel, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum fun ℓ => NSMemAnd.relIncl_le_relIncl_add ℓ (zero_le_mul_factorization2 hφ ℓ) U U' arg6

theorem sumMem_le_sumMem_add2 (hφ : 0 ≤ φ) (h : S.A.Struct70 U) (h' : S.A.Struct70 U') : S.sumMemLogMulRel m φ (U ⊔ U') arg6 ≤
    S.sumMemLogMulRel m φ U arg6 + S.sumMemLogMulRel m φ U' arg6 + ∑ ℓ ∈ fn191 m, Real.log ℓ * S.A.relInclOfToReal ℓ U U' := by
  simp only [sumMemLogMulRel, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum fun ℓ => NSMemAnd.relIncl_le_relIncl_add_relIncl_add_relIncl ℓ S.d (zero_le_mul_factorization2 hφ ℓ) h h' arg6

theorem sumMem_le_sumMem_add_sumMem_add_sum (hφ : 0 ≤ φ) (h : S.A.Struct70 U) (h' : S.A.Struct70 U') : S.sumMemLogMulRel m φ arg6 (U ⊓ U') ≤
    S.sumMemLogMulRel m φ arg6 U + S.sumMemLogMulRel m φ arg6 U' + ∑ ℓ ∈ fn191 m, Real.log ℓ * S.A.relInclOfToReal ℓ U U' := by
  simp only [sumMemLogMulRel, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum fun ℓ => NSMemAnd.relIncl_le_relIncl_add2 ℓ S.d (zero_le_mul_factorization2 hφ ℓ) h h' arg6

theorem log_mul_rel_sub (hφ : 0 ≤ φ) (h : S.A.Struct70 U) (h' : S.A.Struct70 U') :
    Real.log m * φ * rel U U' - S.sumMemLogMulRel m φ U U' ≤ ∑ ℓ ∈ fn191 m, Real.log ℓ * S.A.relInclOfToReal ℓ U U' := by
  rw [sub_le_iff_le_add', log_mul_eq_sum_mem_log_mul]
  simp only [sumMemLogMulRel, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum fun ℓ => NSMemAnd.mul_rel_le_relIncl ℓ S.d (zero_le_mul_factorization2 hφ ℓ) h h'

private theorem zero_le_log_mul (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.relInclOfToReal ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem sum_mem_log_mul_relIncl_le_sum (h : S.A.Struct70 U) (h' : S.A.Struct70 U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.relInclOfToReal ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.relInclOfToReal ℓ U U' :=
  (NSMemAnd.summable_primes_eq_gt2 S.d h h').sum_le_tsum s fun ℓ _ => zero_le_log_mul ℓ

private theorem sum_log_mul_rel (h : S.A.Struct70 U) (h' : S.A.Struct70 U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.sumMemLogMulRel (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.relInclOfToReal ℓ U U' := by
  classical
  have field101 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => fn191 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ x2 => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 x2)
  refine (Finset.sum_le_sum fun f _ => log_mul_rel_sub (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion field101]
  exact sum_mem_log_mul_relIncl_le_sum h h' _

end Index

private theorem zero_lt_lam_mul : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.one_le_lam_and.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem zero_le_mul_lam (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem le143 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.zero_lt_lam_mul] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem tendsto_eq_gt12 (hu : (fn3.fin u).IsValid R) (g : ℝ) (T T' : S.ImpImp2) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((fn3.fin u).depth R * g * rel (S.eqEq6 T) (S.eqEq6 T'))) := by
  refine ((hu.tendsto_eq_gt_log_div_filter_depth.mul_const g).mul (S.someAbbrevEqEq.tendsto_eq_gt_rel_rel T T')).congr' ?_
  filter_upwards [S.one_le_lam_and] with i ⟨h₁, h₂⟩
  simp only [fn3.u]
  field_simp

theorem tendsto_eq_gt_sumMem_mul_lam_div (hu : (fn3.fin u).IsValid R) (hg : 0 ≤ g) (T T' : S.ImpImp2) : Tendsto
    (fun i => S.sumMemLogMulRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.fn115 u g T T')) := by
  refine tendsto5 R.U (C := (fn3.fin u).depth R * g * rel (S.eqEq6 T) (S.eqEq6 T') + 1) ?_
  filter_upwards [(tendsto_eq_gt12 hu g T T').eventually_le_const (lt_add_one _), S.zero_lt_lam_mul] with i hi pos
  rw [abs_of_nonneg (div_nonneg zero_le_sumMem4 pos.le)]
  exact (div_le_div_of_nonneg_right (mul26 (zero_le_mul_lam hg i)) pos.le).trans hi

theorem le_mul19 (hu : (fn3.fin u).IsValid R) (hg : 0 ≤ g) (T T' : S.ImpImp2) :
    S.fn115 u g T T' ≤ (fn3.fin u).depth R * g * rel (S.eqEq6 T) (S.eqEq6 T') :=
  le143 (tendsto_eq_gt_sumMem_mul_lam_div hu hg T T') (tendsto_eq_gt12 hu g T T') (.of_forall fun i => mul26 (zero_le_mul_lam hg i))

theorem le_add17 (hu : (fn3.fin u).IsValid R) (hg : 0 ≤ g) (T T' T'' : S.ImpImp2) :
    S.fn115 u g T T'' ≤ S.fn115 u g T T' + S.fn115 u g T' T'' :=
  le143 (tendsto_eq_gt_sumMem_mul_lam_div hu hg T T'')
    (((tendsto_eq_gt_sumMem_mul_lam_div hu hg T T').add (tendsto_eq_gt_sumMem_mul_lam_div hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => sumMem_le_sumMem_add_sumMem (zero_le_mul_lam hg i))

theorem eq475 (hu : (fn3.fin u).IsValid R) (hg : 0 ≤ g) {V V' : S.ImpImp2} (e : S.eqEq6 T = S.eqEq6 V) (e' : S.eqEq6 T' = S.eqEq6 V') :
    S.fn115 u g T T' = S.fn115 u g V V' := by
  have key : ∀ {T T' V V' : S.ImpImp2}, S.eqEq6 T = S.eqEq6 V → S.eqEq6 T' = S.eqEq6 V' → S.fn115 u g T T' ≤ S.fn115 u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := le_mul19 hu hg T V
      have h₂ := le_mul19 hu hg V' T'
      rw [rel2 e.le, mul_zero] at h₁
      rw [rel2 e'.ge, mul_zero] at h₂
      linarith [le_add17 hu hg T V T', le_add17 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem WordDegExists.le_add_eqGt (h : S.WordDegExists T) (h' : S.WordDegExists T') (hu : (fn3.fin u).IsValid R) (hg : 0 ≤ g) (V : S.ImpImp2) :
    S.fn115 u g (T ⊔ T') V ≤ S.fn115 u g T V + S.fn115 u g T' V + S.eqGtSum T T' :=
  le143 (tendsto_eq_gt_sumMem_mul_lam_div hu hg (T ⊔ T') V)
    ((((tendsto_eq_gt_sumMem_mul_lam_div hu hg T V).add (tendsto_eq_gt_sumMem_mul_lam_div hu hg T' V)).add (h.tendsto_eq_gt_sum_primes_log_mul h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (sumMem_le_sumMem_add2 (zero_le_mul_lam hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_mem_log_mul_relIncl_le_sum (h.word i) (h'.word i) _)))

theorem WordDegExists.le_add_eqGt2 (h : S.WordDegExists T) (h' : S.WordDegExists T') (hu : (fn3.fin u).IsValid R) (hg : 0 ≤ g) (V : S.ImpImp2) :
    S.fn115 u g V (T ⊓ T') ≤ S.fn115 u g V T + S.fn115 u g V T' + S.eqGtSum T T' :=
  le143 (tendsto_eq_gt_sumMem_mul_lam_div hu hg V (T ⊓ T'))
    ((((tendsto_eq_gt_sumMem_mul_lam_div hu hg V T).add (tendsto_eq_gt_sumMem_mul_lam_div hu hg V T')).add (h.tendsto_eq_gt_sum_primes_log_mul h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (sumMem_le_sumMem_add_sumMem_add_sum (zero_le_mul_lam hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_mem_log_mul_relIncl_le_sum (h.word i) (h'.word i) _)))

theorem WordDegExists.sum_fin_depth_mul (h : S.WordDegExists T) (h' : S.WordDegExists T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (fn3.fin (u f)).IsValid R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (fn3.fin (u f)).AbsFinEq R (.fin (u f'))) :
    ∑ f, ((fn3.fin (u f)).depth R * g f * rel (S.eqEq6 T) (S.eqEq6 T') - S.fn115 (u f) (g f) T T') ≤ S.eqGtSum T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendsto_eq_gt12 (hu f).1 (g f) T T').sub (tendsto_eq_gt_sumMem_mul_lam_div (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact le143 lim (h.tendsto_eq_gt_sum_primes_log_mul h') (coprime.mono fun i hi =>
    sum_log_mul_rel (h.word i) (h'.word i) (fun f => zero_le_mul_lam (hu f).2 i) hi)

end ImpImp5
end CoreLib.NSAbsFinEq
