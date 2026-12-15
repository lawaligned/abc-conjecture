module

public import Arithmetic.CoreLib.ModP.DependsOnRV
import Arithmetic.CoreLib.RFiltration.StepLeCompMul
import Arithmetic.CoreLib.RFiltration.InnerEqSubInner
import Arithmetic.CoreLib.ModP.InclOfEqInclOfEq
import Arithmetic.CoreLib.ModP.InnerEqInnerAdd
import Arithmetic.CoreLib.ModP.JointMapEqGt
import Arithmetic.CoreLib.ModP.UnitEqUnit3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def iInfGeZero (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def Eq7 (Ξ x y : M.F) : Prop := iInfGeZero Ξ x y = 0
def jointMapEq (x y : M.F) : Measure ℝ := (RFiltration.joint x y).map fun q => q.1 - q.2

theorem eq497 (V u u' : M.F) (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := FinSystem.dist_smul_eq_dist h t
private theorem inner__unit_eq_inner_5 {N : FinSystem.{0} K} {d : FinSystem.FintypeSubImp M N} {u u' : M.F}
    (e : dist (d.unit2 u) (d.unit2 u') = dist u u') : inner_ (d.unit2 u) (d.unit2 u') = inner_ u u' := by
  rw [inner_, inner_, e, d.nrm_unit_eq_nrm4, d.nrm_unit_eq_nrm4]
private theorem inner__unit_smul_eq {N : FinSystem.{0} K} {d : FinSystem.FintypeSubImp M N} {V : M.F} {V' : N.F} (eq53 : FinSystem.OppositeInner_Eq d V V')
    (u u' : M.F) (t : ℝ≥0) : inner_ (d.unit2 u) (d.unit2 (u' ⊞₂ t • V)) = inner_ (d.unit2 u) (d.unit2 u') + t * inner_ u V := by
  rw [eq53.unit_smul_eq_unit, eq53.opposite2.inner__smul_eq_inner__add_mul_inner_ (eq53.pred5 u') (eq53.pred5 u), eq53.inner__eq]
private theorem inner__inner__add_nrm (u V : M.F) (s : ℝ≥0) : inner_ (u ⊞₂ s • V) V = inner_ u V + s * nrm V ^ 2 := by
  obtain ⟨N, d, V', eq53⟩ := FinSystem.oppositeInner M V
  rw [← eq53.inner__eq, inner__eq_inner_, inner__unit_smul_eq eq53, inner__eq_inner_, eq53.inner__eq, inner__eq_nrm_pow2]
private theorem inner__smul_eq_inner_3 {V u u' : M.F} (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') (s t : ℝ≥0) :
    inner_ (u ⊞₂ s • V) (u' ⊞₂ t • V) = inner_ u u' + t * inner_ u V + s * inner_ u' V + s * t * nrm V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', eq53⟩ := FinSystem.oppositeInner M V
    refine (d.inner__inner__le _ _).trans_eq ?_
    rw [inner__unit_smul_eq eq53, inner__eq_inner_, inner__unit_smul_eq eq53, inner__eq_inner_, inner__unit_eq_inner_5 (eq53.eq497 h), inner__inner__add_nrm]
    ring
  · refine le_of_eq_of_le ?_ (NSFintypeImpZero.inner__add_inner__add_inner__add_inner_ u (s • V) u' (t • V))
    rw [inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_, inner__smul_eq_inner_, inner__eq_nrm_pow2, inner__eq_inner_ V u']
    ring
theorem smul_eq_add_smul3 (V u u' : M.F) (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : nrm ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = nrm ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_inner_3 h, inner__smul_eq_mul_inner_2, nrm_smul_eq_mul_nrm, inner__eq_inner_ _ V, h, NNReal.coe_add]
    ring
  refine (eq298 ((sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 sq).ge ?_).symm
  have h₁ := NSFintypeImpZero.inner__add_inner__add_inner__add_inner_ (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := NSFintypeImpZero.inner__add_inner__add_inner__add_inner_ (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := inner__add_inner__inner_ u u u'
  have h₄ := inner__add_inner__inner_ u' u u'
  rw [inner__eq_nrm_pow2, inner__eq_inner_ _ (_ ⊞₂ _)] at h₃ h₄
  rw [inner__eq_inner_ u' u] at h₄
  rw [sq]
  simp only [nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_, inner__eq_nrm_pow2, nrm_smul_eq_mul_nrm, inner__eq_inner_ _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem jointMap_eq_jointMap (V u u' : M.F) (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') :
    jointMapEq (u ⊞₂ V) (u' ⊞₂ V) = jointMapEq u u' := by
  obtain ⟨N, d, V', eq53⟩ := FinSystem.oppositeInner M V
  have law : ∀ x y : M.F, dist (d.unit2 x) (d.unit2 y) = dist x y → RFiltration.joint x y = RFiltration.joint (d.unit2 x) (d.unit2 y) :=
    fun x y e => (RFiltration.joint_pushforward_eq_joint _ _ _ (inner__unit_eq_inner_5 e).le).symm
  have box : ∀ x, d.unit2 (x ⊞₂ V) = d.unit2 x ⊞₂ d.unit2 V := fun x => d.unit_eq_unit8 (eq53.inner__eq x)
  have e : dist (d.unit2 (u ⊞₂ V)) (d.unit2 (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, eq53.opposite2.dist_dist2 (eq53.pred5 u) (eq53.pred5 u'), eq53.eq497 h, ← eq497 V u u' h 1, one_smul]
  rw [jointMapEq, jointMapEq, law _ _ e, law _ _ (eq53.eq497 h), box, box]
  exact NSFintypeImpZero.joint_map_eq_gt eq53.opposite2 (eq53.pred5 u) (eq53.pred5 u')
theorem smul_eq_add_smul6 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  RFiltration.smul_eq_add_smul2 x V s t
theorem dist_pow_eq_dist6 {𝒦 S2 : Set M.F} (h6 : ZeroZero 𝒦) (h8 : ZeroZero S2) (h : ∀ x ∈ 𝒦, ∀ y ∈ S2, inner_ x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ S2) (hy' : y' ∈ S2) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_ (x ⊞₂ y) (x' ⊞₂ y') = inner_ x x' + inner_ y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨NSFintypeImpZero.dist_pow_eq_dist3 h6 h8 h hx hx' hy hy', NSFintypeImpZero.inner__eq_inner__add h6 h8 h hx hx' hy hy', NSFintypeImpZero.eq335 h6 h8 h hx hx' hy hy'⟩
private theorem inner__smul_eq_inner__smul_add_inner_ (x x' : M.F) (a c : ℝ≥0) :
    inner_ x' (a • x ⊞₂ c • x) = inner_ x' (a • x) + inner_ x' (c • x) := by
  simp only [smul_eq_add_smul5, inner__smul_eq_mul_inner_2, NNReal.coe_add, add_mul]
private theorem smul_eq_add_smul_add_smul (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [smul_eq_add_smul3 x' _ _ (inner__smul_eq_inner__smul_add_inner_ x x' a c), smul_eq_add_smul5]
theorem zeroMem_abs_exists_ge (x x' : M.F) : ZeroMemSmulGeZero {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [smul_eq_smul, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, smul_eq_add_smul_add_smul x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [smul_eq_add_smul_add_smul, inner__smul_eq_inner_3 (inner__smul_eq_inner__smul_add_inner_ x x' _ _), inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_2, NNReal.coe_add]
    ring
theorem inner__smul_eq_zero {u x x' : M.F} (h : inner_ u x = 0) (h' : inner_ u x' = 0) (h'' : inner_ u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    inner_ u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ inner_ u (c • x ⊞₂ d • x') := fun c d => by
    simpa [inner__smul_eq_mul_inner_2, h, h'] using inner__add_inner__inner_ u (c • x) (d • x')
  have sum := inner__add_inner__inner_ u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [smul_eq_add_smul_add_smul, add_comm b a, ← smul_eq_smul, inner__smul_eq_mul_inner_2] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem iInf_eq_iInf6 {N : FinSystem.{0} K} {d : FinSystem.FintypeSubImp M N} {Ξ : M.F} {f3 : N.F} (h : FinSystem.OppositeInner_Eq d Ξ f3) (x y : M.F) :
    iInfGeZero Ξ x y = dist (d.unit2 x) (d.unit2 y) := (h.dist_unit_eq_iInf x y).symm
private theorem iInf_le_dist_smul (Ξ x y : M.F) (t : ℝ≥0) : iInfGeZero Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem tendsto_ge_zero_eq2 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (iInfGeZero Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_ge_zero_eq_gt_dist_smul Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem zero_le_iInf (Ξ x y : M.F) : 0 ≤ iInfGeZero Ξ x y := le_ciInf fun _ => dist_nonneg
theorem iInf_le_dist3 (Ξ x y : M.F) : iInfGeZero Ξ x y ≤ dist x y := by simpa using iInf_le_dist_smul Ξ x y 0
theorem iInf_eq_iInf9 (Ξ x y : M.F) : iInfGeZero Ξ x y = iInfGeZero Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem iInf_le_iInf_add_iInf (Ξ x y z : M.F) : iInfGeZero Ξ x z ≤ iInfGeZero Ξ x y + iInfGeZero Ξ y z := by
  obtain ⟨N, d, f3, eq53⟩ := FinSystem.oppositeInner M Ξ
  simp only [iInf_eq_iInf6 eq53, dist_triangle]
theorem iInf_smul_eq_mul (Ξ x y : M.F) (c : ℝ≥0) : iInfGeZero Ξ (c • x) (c • y) = c * iInfGeZero Ξ x y := by
  obtain ⟨N, d, f3, eq53⟩ := FinSystem.oppositeInner M Ξ
  simp only [iInf_eq_iInf6 eq53, d.unit_smul_eq_smul_unit, MetricCone.dist_smul_eq_mul_dist]
theorem aux449 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : Eq7 Ξ x y :=
  le_antisymm ((iInf_le_dist_smul Ξ x y t).trans_eq (dist_eq_zero.2 h)) (zero_le_iInf Ξ x y)
private theorem iff_unit_eq_unit {N : FinSystem.{0} K} {d : FinSystem.FintypeSubImp M N} {Ξ : M.F} {f3 : N.F} (eq53 : FinSystem.OppositeInner_Eq d Ξ f3)
    {x y : M.F} : Eq7 Ξ x y ↔ d.unit2 x = d.unit2 y := by rw [Eq7, iInf_eq_iInf6 eq53, dist_eq_zero]
theorem Eq7.lawOn {Ξ x y : M.F} (h : Eq7 Ξ x y) : x.lawOn = y.lawOn ∧ nrm x = nrm y ∧ inner_ Ξ x = inner_ Ξ y := by
  obtain ⟨N, d, f3, eq53⟩ := FinSystem.oppositeInner M Ξ
  have e := (iff_unit_eq_unit eq53).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.unit_lawOn_eq_lawOn2, e, d.unit_lawOn_eq_lawOn2]
  · rw [← d.nrm_unit_eq_nrm4, e, d.nrm_unit_eq_nrm4]
  · rw [inner__eq_inner_, ← eq53.inner__eq, e, eq53.inner__eq, inner__eq_inner_]
theorem zero_iff_eq {x y : M.F} : Eq7 0 x y ↔ x = y := by simp [Eq7, iInfGeZero]
section Pred51
variable {Ξ f3 : M.F} (o1 : RFiltration.Opposite Ξ f3)
include o1
theorem iInf_eq_dist4 {y y' : M.F} (hy : RFiltration.Pred64 Ξ f3 y) (hy' : RFiltration.Pred64 Ξ f3 y') : iInfGeZero Ξ y y' = dist y y' := by
  simp only [iInfGeZero, (o1.smul _).dist_dist2 (o1.pred_smul7 hy _) (o1.pred_smul7 hy' _), ciInf_const]
private theorem inner__unit_eq_inner_7 {N : FinSystem.{0} K} {d : FinSystem.FintypeSubImp M N} {V' : N.F} (eq53 : FinSystem.OppositeInner_Eq d Ξ V') {y y' : M.F}
    (hy : RFiltration.Pred64 Ξ f3 y) (hy' : RFiltration.Pred64 Ξ f3 y') : inner_ (d.unit2 y) (d.unit2 y') = inner_ y y' :=
  inner__unit_eq_inner_5 ((iInf_eq_iInf6 eq53 y y').symm.trans (iInf_eq_dist4 o1 hy hy'))
theorem inner__le_inner__add_iInf_mul_nrm {x y u : M.F} (hy : RFiltration.Pred64 Ξ f3 y) (hu : RFiltration.Pred64 Ξ f3 u) :
    inner_ x u ≤ inner_ y u + iInfGeZero Ξ x y * nrm u := by
  obtain ⟨N, d, V', eq53⟩ := FinSystem.oppositeInner M Ξ
  have subLe := inner__sub_inner__le_nrm_mul_dist (d.unit2 u) (d.unit2 x) (d.unit2 y)
  rw [inner__unit_eq_inner_7 o1 eq53 hu hy, d.nrm_unit_eq_nrm4, ← iInf_eq_iInf6 eq53, inner__eq_inner_ u y] at subLe
  linarith [d.inner__inner__le u x, inner__eq_inner_ u x]
theorem inner__le_inner__and_inner__le_inner_ {x x' y y' : M.F} (hy : RFiltration.Pred64 Ξ f3 y) (hy' : RFiltration.Pred64 Ξ f3 y') (h : Eq7 Ξ x y) (h' : Eq7 Ξ x' y') :
    inner_ x x' ≤ inner_ y y' ∧ (inner_ y y' ≤ inner_ x x' → Eq7 Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', eq53⟩ := FinSystem.oppositeInner M Ξ
  rw [iff_unit_eq_unit eq53] at h h' ⊢
  have aux25 := inner__unit_eq_inner_7 o1 eq53 hy hy'
  have e : inner_ (d.unit2 x) (d.unit2 x') = inner_ y y' := by rw [h, h', aux25]
  refine ⟨(d.inner__inner__le x x').trans_eq e, fun le => ?_⟩
  rw [d.unit_eq_unit8 (le_antisymm (e.trans_le le) (d.inner__inner__le x x')), d.unit_eq_unit8 aux25, h, h']
theorem nrm_inclOf_pow_add {x y : ℕ → M.F} (hy : ∀ i, RFiltration.Pred64 Ξ f3 (y i)) (h : ∀ i, Eq7 Ξ (x i) (y i)) (N : ℕ) :
    nrm (inclOf x N) ^ 2 + iInfGeZero Ξ (inclOf x N) (inclOf y N) ^ 2 ≤ nrm (inclOf y N) ^ 2 := by
  obtain ⟨N', d, V', eq53⟩ := FinSystem.oppositeInner M Ξ
  have e : ∀ i, d.unit2 (x i) = d.unit2 (y i) := fun i => (iff_unit_eq_unit eq53).1 (h i)
  have map : d.unit2 (inclOf y N) = inclOf (fun i => d.unit2 (y i)) N :=
    inclOf_eq_inclOf_eq o1.isClosedConvex_abs_pred (fun u hu u' hu' => (iInf_eq_iInf6 eq53 u u').symm.trans (iInf_eq_dist4 o1 hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := dist_structureEq_pow_add_sum_mem_mul (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.unit2 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.unit2 (inclOf x N))
  have subLe : ∑ i ∈ Finset.range (N + 1), dist (d.unit2 (inclOf x N)) (d.unit2 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (inclOf x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← iInf_eq_iInf6 eq53]
    exact pow_le_pow_left₀ (zero_le_iInf _ _ _) (iInf_le_dist3 _ _ _) 2
  have hx := (inclOf_mem x N).2.1
  have hy' := (inclOf_mem (fun i => d.unit2 (y i)) N).2.1
  simp only [← e, d.nrm_unit_eq_nrm4] at hy'
  simp only [e] at hy'
  rw [← inclOf, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← iInf_eq_iInf6 eq53,
    d.nrm_unit_eq_nrm4] at var
  linarith [div_le_div_of_nonneg_right subLe pos.le]
end Pred51
theorem aux395 {Ξ V V₁ V₂ x x' : M.F} (h : Eq7 Ξ x x') (o₁ : RFiltration.Opposite V V₁) (o₂ : RFiltration.Opposite V V₂)
    (k₁ : RFiltration.Pred64 V V₁ x) (k₁' : RFiltration.Pred64 V V₁ Ξ) (k₂ : RFiltration.Pred64 V V₂ x') (k₂' : RFiltration.Pred64 V V₂ Ξ) :
    Eq7 (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (iInf_le_dist_smul _ x x' t).trans ?_) h) (zero_le_iInf _ _ _)
  rw [smul_eq_smul, ← (o₁.smul t).eq463 (o₁.pred_smul7 k₁ t) (o₁.pred_smul7 (o₁.pred_smul6 k₁' t) t),
    ← (o₂.smul t).eq463 (o₂.pred_smul7 k₂ t) (o₂.pred_smul7 (o₂.pred_smul6 k₂' t) t)]
  simpa using dist_dist2 (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem dimOf_eq_iSup_along_eq_step {a b b' : M.F} (h : RFiltration.Opposite a b) (h' : RFiltration.Opposite a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, RFiltration.Pred64 a b (x i) ∧ RFiltration.Pred64 a b' (x i))
    (hy : ∀ k, RFiltration.Pred64 a b (y k) ∧ RFiltration.Pred64 a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    FinSystem.dimOf (M := M) ((⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, LatticeSystem.Sub.along (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    FinSystem.dimOf (M := M) ((⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, LatticeSystem.Sub.along (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  NSFintypeImpZero.dimOf_eq_iSup_along_eq_step h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end CoreLib.ModP
