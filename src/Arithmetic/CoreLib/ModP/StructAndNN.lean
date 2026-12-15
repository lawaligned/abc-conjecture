module

public import Arithmetic.CoreLib.ModP.WindowInd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLineZeroEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)}

section Sec67
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem invFun_ptEmb_eq_fbar2 (v : OnePoint (ZMod p)) : Function.invFun (ptEmb (K := Fbar p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
theorem eqGt_eq_eqGt8 (h : ∀ v ∈ C, z v = z' v) : eqGtEq5 p C z s = eqGtEq5 p C z' s :=
  frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 fn94
    rw [invFun_ptEmb_eq_fbar2, h w hw]
theorem dist_eqGt_le_sum_mem_dist : dist (eqGtEq5 p C z s) (eqGtEq5 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (dist_frobLimit_le_sum_mem_dist p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, invFun_ptEmb_eq_fbar2]
theorem sum_mem_inner__le_inner__eqGt (u : M.F) : ∑ v ∈ C, inner_ (z v) u ≤ inner_ (eqGtEq5 p C z s) u := by
  refine (sum_mem_inner__le2 p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, invFun_ptEmb_eq_fbar2]
private theorem pred_invFun_ptEmb_eq {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Struct39 n n' (z v)) :
    ∀ v ∈ C.map (ptEmb p), RFiltration.Pred64 n n' (z (Function.invFun (ptEmb (K := Fbar p) p) v)) := fun v fn94 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 fn94
  rw [invFun_ptEmb_eq_fbar2]
  exact (RFiltration.Opposite.eq_pred_iff hn _).2 (hk w hw)
theorem struct_eqGt {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Struct39 n n' (z v)) :
    MetricCone.Struct39 n n' (eqGtEq5 p C z s) :=
  (RFiltration.Opposite.eq_pred_iff hn _).1 (pred_frobLimit2 p _ _ _ hn (pred_invFun_ptEmb_eq C hn hk))
theorem eqGt_eq_gt_smul_eq_eqGt_card {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Struct39 n n' (z v)) (c : ℝ≥0) :
    eqGtEq5 p C (fun v => z v ⊞₂ c • n) s = eqGtEq5 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (frobLimit_eq_gt_smul p _ _ _ hn (pred_invFun_ptEmb_eq C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end Sec67

structure Struct56 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  n₀'EqZero : n₀ ⊞₂ n₀' = 0
  field78 : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.Struct39 n₀ n₀' n₁
def StructAndStruct (n₀ n₀' n₁ n₁' x : M.F) : Prop := MetricCone.Struct39 n₀ n₀' x ∧ MetricCone.Struct39 n₁ n₁' x

namespace Struct56
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : Struct56 n₀ n₀' n₁ n₁')
include T
theorem structAnd_n₀'_n₁' (hx : StructAndStruct n₀ n₀' n₁ n₁' x) (hy : StructAndStruct n₀ n₀' n₁ n₁' y) : StructAndStruct n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.n₀'EqZero hx.1 hy.1, .box T.field78 hx.2 hy.2⟩
theorem structAnd_n₀'_n₁'_eqGt {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, StructAndStruct n₀ n₀' n₁ n₁' (z v)) (s) : StructAndStruct n₀ n₀' n₁ n₁' (eqGtEq5 p C z s) :=
  ⟨struct_eqGt C s T.n₀'EqZero fun v fn94 => (hz v fn94).1, struct_eqGt C s T.field78 fun v fn94 => (hz v fn94).2⟩
private theorem struct_n₀'_smul (hx : MetricCone.Struct39 n₀ n₀' x) (c : ℝ≥0) : MetricCone.Struct39 n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.n₀'EqZero hx (T.keep.smul c)
theorem shift (hx : MetricCone.Struct39 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_eq_smul, eq70 (c • n₀), Struct39.eq520 (smul_zero2 T.n₀'EqZero c) (hx.smul8 c) ((T.keep.smul c).smul8 c)]
theorem eq520 (hx : StructAndStruct n₀ n₀' n₁ n₁' x) (hy : StructAndStruct n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.structAnd_n₀'_n₁' hx hy).1, T.shift hy.1, Struct39.eq520 (smul_zero2 T.field78 c) (hx.2.smul8 c) (hy.2.smul8 c),
    Struct39.eq520 (smul_zero2 T.n₀'EqZero c) (hx.1.smul8 c) ((T.struct_n₀'_smul hy.1 c).smul8 c)]
theorem dist_dist2 (hx : StructAndStruct n₀ n₀' n₁ n₁' x) (hy : StructAndStruct n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    Struct39.dist_dist2 (smul_zero2 T.n₀'EqZero c) ((T.struct_n₀'_smul hx.1 c).smul8 c) ((T.struct_n₀'_smul hy.1 c).smul8 c),
    Struct39.dist_dist2 (smul_zero2 T.field78 c) (hx.2.smul8 c) (hy.2.smul8 c)]
theorem eq532 (hx : StructAndStruct n₀ n₀' n₁ n₁' x) (hy : StructAndStruct n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.structAnd_n₀'_n₁' hx hy).1, Struct39.eq520 (smul_zero2 T.field78 c) (hx.2.smul8 c) (hy.2.smul8 c),
    eq70 x (y ⊞₂ c • n₁),
    Struct39.eq520 (smul_zero2 T.n₀'EqZero c) ((T.struct_n₀'_smul hy.1 c).smul8 c) (hx.1.smul8 c), eq70 (c • n₀) x,
    eq70 (c • n₁) y, eq70]
theorem inner__eq_inner_17 (hx : MetricCone.Struct39 n₀ n₀' x) : inner_ x (n₀ ⊞₂ n₁) = inner_ x n₀ + inner_ x n₁ := by
  rw [eq70, Struct39.inner__add_inner__inner_ T.n₀'EqZero T.keep hx, add_comm]
theorem eqGt_eq_gt_smul3 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, StructAndStruct n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    eqGtEq5 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = eqGtEq5 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [eqGt_eq_eqGt8 C s fun v fn94 => T.shift (hz v fn94).1 c, eqGt_eq_gt_smul_eq_eqGt_card C s T.n₀'EqZero fun v fn94 => T.struct_n₀'_smul (hz v fn94).1 c,
    eqGt_eq_gt_smul_eq_eqGt_card C s T.field78 fun v fn94 => (hz v fn94).2, T.shift (T.structAnd_n₀'_n₁'_eqGt hz s).1]
end Struct56

theorem inner__eqGt_eq_zero {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, inner_ (z v) n = 0 ∧ inner_ (z v) n' = 0) (s) : inner_ (eqGtEq5 p C z s) n = 0 := by
  have a := sum_mem_inner__le_inner__eqGt (z := z) C s n
  have b := sum_mem_inner__le_inner__eqGt (z := z) C s n'
  rw [Finset.sum_eq_zero fun v fn94 => (h v fn94).1] at a
  rw [Finset.sum_eq_zero fun v fn94 => (h v fn94).2] at b
  linarith [inner__add_inner__le hn (eqGtEq5 p C z s)]

theorem admissibleWt_zero : AdmissibleWt p 0 := AdmissibleWt.const 0
theorem integrable_eq_gt_mul2 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨field91, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp field91).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section FinSystemZeroFbarMassTotalOf
variable (B : FinSystemZeroFbarMassTotalOf p M) {d d' : Vec p} {a b a' b' : ℝ → ℝ≥0}
theorem zero_eq_zero (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.zModNeZeroImpSmul admissibleWt_zero 0 hd
theorem dist_eq3 (ha : AdmissibleWt p a) (ha' : AdmissibleWt p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : AdmissibleWt p a) (hb : AdmissibleWt p b) => integrable_eq_gt_mul2 B.ico_one_eq_zero2 ha hb
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, B.inner__eq3 ha ha hd, B.inner__eq3 ha' ha' hd, B.inner__eq3 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem zeroZero_abs_exists_admissibleWt_and_eq (hd : d ≠ 0) : ZeroZero {x | ∃ a, AdmissibleWt p a ∧ B.F a d = x} where
  zero := ⟨0, admissibleWt_zero, zero_eq_zero B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.zModNeZeroImpSmul ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.add_eq15 ha hb hd⟩
theorem dist_pow_eq_dist (hd : LinearIndependent (ZMod p) ![d, d']) (ha : AdmissibleWt p a) (hb : AdmissibleWt p b)
    (ha' : AdmissibleWt p a') (hb' : AdmissibleWt p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (dist_pow_eq_dist6 (zeroZero_abs_exists_admissibleWt_and_eq B (hd.ne_zero 0)) (zeroZero_abs_exists_admissibleWt_and_eq B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.inner__eq_zero13 ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end FinSystemZeroFbarMassTotalOf

end CoreLib.ModP.NSLineZeroEq
