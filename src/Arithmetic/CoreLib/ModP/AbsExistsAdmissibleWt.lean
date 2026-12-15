module

public import Arithmetic.CoreLib.ModP.DimOfUnitInclude

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStructStructStruct
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M)

section Sec74
variable {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') {d : Vec p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem mem_ico_one {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_eq_gt {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((mem_ico_one h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem integrable_eq_gt_mul2 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_eq_gt (hγ.mul hγ') h
include hd
include hγ' in
theorem eq323 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.eq323 hγ hγ' ((mem_ico_one B.ico_one_eq_zero2).mono h) hd
theorem eq_zero72 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [eq323 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.zModNeZeroImpSmul hγ 0 hd, MetricCone.zero_ge_zero_smul]
include hγ' in
theorem dist_le_sqrt {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := integrable_eq_gt_mul2 hγ hγ B.ico_one_eq_zero2
  have i₂ := integrable_eq_gt_mul2 hγ' hγ' B.ico_one_eq_zero2
  have i₃ := (integrable_eq_gt_mul2 hγ hγ' B.ico_one_eq_zero2).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, B.inner__eq3 hγ hγ hd, B.inner__eq3 hγ' hγ' hd, B.inner__eq3 hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((mem_ico_one B.ico_one_eq_zero2).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end Sec74

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
theorem mulSum_mem_and_mulSum (h : s ≠ t) : ∃ 𝒦 : Set M.F, ZeroMemSmulGeZero 𝒦 ∧ ∀ γ, AdmissibleWt p γ → mulSum B γ s ∈ 𝒦 ∧ mulSum B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := covec_isFinCovec_and_eq _ (linearIndependent_zMod_absInfty2 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux379 _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def zeroEqGt (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem zeroEq_ne (t : OnePoint (ZMod p)) : zeroEqGt t ≠ t := by induction t <;> simp [zeroEqGt]
include hγ
theorem smul_eq_smul31 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.zModNeZeroImpSmul hγ c (ne_zero12 0), B.zModNeZeroImpSmul hγ c (ne_zero12 1), smul_eq_smul]
include hγ'
theorem mulSum_eq_mulSum_add {β β'} (hβ : AdmissibleWt p β) (hβ' : AdmissibleWt p β') (h : s ≠ t) :
    mulSum B γ s ⊞₂ mulSum B γ' t ⊞₂ (mulSum B β s ⊞₂ mulSum B β' t) = mulSum B (γ + β) s ⊞₂ mulSum B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := mulSum_mem_and_mulSum B h
  rw [flat.eq368 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.add_eq15 hγ hβ (absInfty_ne_zero2 s), ← B.add_eq15 hγ' hβ' (absInfty_ne_zero2 t)]
theorem add_eq13 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := zeroEq_ne (p := p) OnePoint.infty
  rw [(eq_mulSum_and_eq B (hγ.add hγ') h).1, (eq_mulSum_and_eq B hγ h).1, (eq_mulSum_and_eq B hγ' h).1, mulSum_eq_mulSum_add B hγ hγ hγ' hγ' h]
theorem inner__mulSum_eq_integral (t) : inner_ (mulSum B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := mulSum_mem_and_mulSum B (zeroEq_ne t)
  rw [(eq_mulSum_and_eq B hγ' (zeroEq_ne t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    inner__mulSum_eq_integral_mul_zero B hγ hγ', inner__mulSum_eq_integral_mul_zero B hγ hγ']
  simp [(zeroEq_ne t).symm]
theorem dist_le_mul4 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := dist_le_sqrt B hγ hγ' (ne_zero12 0) hε h
  have h₁ := dist_le_sqrt B hγ hγ' (ne_zero12 1) hε h
  exact (dist_dist2 _ _ _ _).trans (by linarith)
end Frame

def absExistsAdmissibleWt (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, AdmissibleWt p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, AdmissibleWt p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (mulSum B b t, hyp B b (zeroEqGt t))}
theorem eqMem_absExists (σ : ℝ → OnePoint (ZMod p)) : EqMem (absExistsAdmissibleWt B σ) where
  opposite2 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [opposite7 B ha, B.opposite2 hb (isFinCovec_absInfty _) (absInfty_ne_zero (zeroEq_ne t))]
  pred5 := by
    have ne := zeroEq_ne (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(eq_mulSum_and_eq B ha ne).1, (eq_mulSum_and_eq B ha ne).2]
        exact ⟨Struct39.box (opposite7 B ha') (struct_struct_struct B ha' ha _).2.1 (struct_struct_struct B ha' ha _).2.1,
          Struct39.box (opposite7 B ha') (struct_struct_struct B ha' ha _).2.2 (struct_struct_struct B ha' ha _).2.2⟩
      · have o := B.opposite2 hb' (isFinCovec_absInfty _) (absInfty_ne_zero (zeroEq_ne t'))
        have k := pred_and_pred2 o (opposite7 B ha) (((opposite7 B ha).eq_pred_iff _).2 (struct_struct_struct B ha hb' t').2.1)
          (((opposite7 B ha).eq_pred_iff _).2 (struct_struct_struct B ha hb' (zeroEqGt t')).2.2)
        exact ⟨(o.eq_pred_iff _).1 k.1, (o.eq_pred_iff _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(struct_struct_struct B ha' hb t).2.1, (struct_struct_struct B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [Struct39, inner__mulSum_eq_integral_mul_zero B hb hb', inner__mulSum_eq_zero_sub_integral_mul B hb hb', inner__eq_integral_mul B hb hb', inner__eq_inner_ (hyp B b _) (mulSum B b' t),
          inner__mulSum_eq_zero_sub_integral_mul B hb' hb, (zeroEq_ne t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h6 : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [Struct39, inner__mulSum_eq_zero B hb hb' h0, inner__eq_inner_ (hyp B b _) (mulSum B b' t'), inner__mulSum_eq_zero B hb' hb h6]
theorem def_absExists {B : FinSystemZeroFbarMassTotalOf p M} {y : M.F} (h : B.IsFinCovecImpNe y) (σ) : Def4 (absExistsAdmissibleWt B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(pred56 ha h).struct_struct_struct ha, (pred56 hb h).aux476 hb (zeroEq_ne t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ bigSum Finset.univ fun t => mulSum B (b t) t
def mulAddSum (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure Struct11 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : AdmissibleWt p a
  field32 : ∀ t, AdmissibleWt p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace Struct11
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : Struct11 σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem mem_absExists5 : V B a ∈ absExistsEqZeroAnd (absExistsAdmissibleWt B σ) := (eqMem_absExists B σ).mem61 (.inl ⟨a, h.base, rfl⟩)
theorem mulSum_mem_absExists (t) : mulSum B (b t) t ∈ absExistsEqZeroAnd (absExistsAdmissibleWt B σ) :=
  (eqMem_absExists B σ).mem61 (.inr ⟨b t, t, h.field32 t, h.supp t, rfl⟩)
theorem mem61 : field B a b ∈ absExistsEqZeroAnd (absExistsAdmissibleWt B σ) :=
  (eqMem_absExists B σ).zeroMem_absExists.box _ (h.mem_absExists5 B) _ ((eqMem_absExists B σ).zeroMem_absExists.bigSum_mem fun t _ => h.mulSum_mem_absExists B t)
theorem field_add_eq_field2 (h' : Struct11 σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (eqMem_absExists B σ).zeroMem_absExists
  rw [field, field, field, flat.eq368 (h.mem_absExists5 B) (flat.bigSum_mem fun t _ => h.mulSum_mem_absExists B t) (h'.mem_absExists5 B)
    (flat.bigSum_mem fun t _ => h'.mulSum_mem_absExists B t), add_eq13 B h.base h'.base,
    ← flat.bigSum_eq_bigSum_eq_gt (fun t _ => h.mulSum_mem_absExists B t) fun t _ => h'.mulSum_mem_absExists B t]
  exact congrArg _ (bigSum_eq_bigSum4 fun t _ => B.add_eq15 (h.field32 t) (h'.field32 t) (absInfty_ne_zero2 t))
theorem inner__field_eq_zero {y : M.F} (hy : B.IsFinCovecImpNe y) : inner_ y (field B a b) = 0 := by
  have cone := (eqMem_absExists B σ).zeroZero_abs_mem_absExists (def_absExists hy σ)
  have h6 : ∀ γ, AdmissibleWt p γ → ∀ t, inner_ y (mulSum B γ t) = 0 := fun γ hγ t => (hy.field44 hγ).1 _ (absInfty_ne_zero2 t)
  refine (cone.box _ ⟨h.mem_absExists5 B, ?_⟩ _ (cone.bigSum fun t _ => ⟨h.mulSum_mem_absExists B t, h6 _ (h.field32 t) t⟩)).2
  have pos := pred56 h.base hy
  have pair := eq_mulSum_and_eq B h.base (zeroEq_ne OnePoint.infty)
  have h₁ : 0 ≤ inner_ y (V B a) := pair.1 ▸ zero_le_inner_2 (pos _).1 (pos _).1
  have h₂ : 0 ≤ inner_ y (V' B a) := pair.2 ▸ zero_le_inner_2 (pos _).2 (pos _).2
  linarith [(opposite7 B h.base).inner__inner__le y]
open Classical in
theorem field_eq_mulSum_add_mulSum_add_bigSum (hst : s ≠ t) : field B a b = mulSum B (a + b s) s ⊞₂ mulSum B (a + b t) t ⊞₂
    bigSum ((Finset.univ.erase s).erase t) fun u => mulSum B (b u) u := by
  have flat := (eqMem_absExists B σ).zeroMem_absExists
  rw [field, flat.bigSum_univ_eq hst (h.mulSum_mem_absExists B), ← flat.eq520 (h.mem_absExists5 B)
    (flat.box _ (h.mulSum_mem_absExists B s) _ (h.mulSum_mem_absExists B t)) (flat.bigSum_mem fun u _ => h.mulSum_mem_absExists B u),
    (eq_mulSum_and_eq B h.base hst).1, mulSum_eq_mulSum_add B h.base h.base (h.field32 s) (h.field32 t) hst]
theorem field_eq_mulSum_add (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = mulSum B (a + b s) s ⊞₂ mulSum B (a + b t) t := by
  rw [h.field_eq_mulSum_add_mulSum_add_bigSum B hst, bigSum_eq_zero2, zero_eq]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact eq_zero72 B (h.field32 u) (absInfty_ne_zero2 u) (h0 u hu.2.1 hu.1)
theorem field_eq_mulSum (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ mulSum B (b s) s := by
  rw [field, (eqMem_absExists B σ).zeroMem_absExists.bigSum_eq3 (u := fun t => mulSum B (b t) t) (Finset.mem_univ s) (h.mulSum_mem_absExists B s)
    fun u _ hu => eq_zero72 B (h.field32 u) (absInfty_ne_zero2 u) (h0 u hu)]
theorem dist_field_le_add {σ'} (h' : Struct11 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (dist_dist2 _ _ _ _).trans (add_le_add (dist_le_mul4 B h.base h'.base hε ha) ((dist_bigSum_le_sum_mem_dist _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => dist_le_sqrt B (h.field32 t) (h'.field32 t) (absInfty_ne_zero2 t) hε (hb t)
theorem integrable_eq_gt_mulAdd {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => mulAddSum (a μ) fun t => b t μ) m :=
  ((integrable_eq_gt_mul2 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_eq_gt_mul2 (h.field32 t) h.base hm).const_mul 2).add (integrable_eq_gt_mul2 (h.field32 t) (h.field32 t) hm))
theorem nrm_field_pow_eq : nrm (field B a b) ^ 2 = ∫ μ, mulAddSum (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (eqMem_absExists B σ).zeroMem_absExists
  have mem := fun t (_ : t ∈ Finset.univ) => h.mulSum_mem_absExists B t
  have h6 : inner_ (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (eq_mulSum_and_eq B h.base (zeroEq_ne OnePoint.infty)).1
    have add := Struct39.inner__eq_inner__add_inner_2 (opposite7 B h.base) (struct_struct_struct B h.base h.base (zeroEqGt OnePoint.infty)).2.1
      (struct_struct_struct B h.base h.base OnePoint.infty).2.1
    rw [← pair, inner__eq_inner_ _ (mulSum B a _), inner__eq_inner_ _ (mulSum B a _), inner__mulSum_eq_integral B h.base h.base,
      inner__mulSum_eq_integral B h.base h.base] at add
    rw [add, two_mul]
  have eqGtEq4 : ∀ t, inner_ (bigSum Finset.univ fun u => mulSum B (b u) u) (mulSum B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [inner__eq_inner_ _ (mulSum B (b t) t), flat.sum_mem_inner__inner__bigSum (h.mulSum_mem_absExists B t) mem, inner__mulSum_eq_integral_mul_zero B (h.field32 t) (h.field32 _)]
  have h8 : ∀ t, inner_ (V B a) (mulSum B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [inner__eq_inner_, inner__mulSum_eq_integral B (h.field32 t) h.base]
  have i₁ := (integrable_eq_gt_mul2 h.base h.base B.ico_one_eq_zero2).const_mul 2
  have i₂ := fun t => (integrable_eq_gt_mul2 (h.field32 t) h.base B.ico_one_eq_zero2).const_mul 2
  have i₃ := fun t => integrable_eq_gt_mul2 (h.field32 t) (h.field32 t) B.ico_one_eq_zero2
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, nrm_pow_eq_nrm_pow_add_nrm, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, h6, flat.sum_mem_inner__inner__bigSum (flat.bigSum_mem mem) mem,
    flat.sum_mem_inner__inner__bigSum (h.mem_absExists5 B) mem]
  simp only [eqGtEq4, h8, mulAddSum]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end Struct11

end CoreLib.ModP.NSStructStructStruct
