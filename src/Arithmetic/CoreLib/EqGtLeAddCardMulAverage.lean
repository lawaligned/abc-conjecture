module

public import Arithmetic.CoreLib.FiniteEqEqGt
import Arithmetic.CoreLib.NSAlongLePow.TendstoGeZeroEq
import Arithmetic.CoreLib.RFiltration.StepLeCompMul

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalOf = 1) (fn94 : ExistsEqOne v)
include hm fn94
theorem eq_gt_le_add_card_mul_average (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    fn254 v (fun i => z ⊞₂ y i) β ≤ fn254 v y β + Fintype.card ρ * z.average := by
  rw [eq_ofData_average hm fn94, eq_ofData_average hm fn94, ← NSAlongLePow.average_eq_card_mul, add_comm, ← RFiltration.average_eq_average_add_average]
  exact RFiltration.average_le_average (NSAlongLePow.ofData_eq_gt_step fn94 z y β)
theorem eq_gt_unit_le {M' : FinSystem.{u} K} (d : FinSystem.FintypeSubImp M M') (y : κ → M.F) (β : κ → ℝ) :
    fn254 v (fun i => d.unit2 (y i)) β ≤ fn254 v y β :=
  integral_mono (integrable_dimOf2 (d.totalOf.trans hm) fn94 _ β) (integrable_dimOf2 hm fn94 y β)
    fun _ => sub_le_sub_right (NSAlongLePow.dimOf_iSup_eq_gt2 d _) _
theorem antitone_ge_zero_eq {z : M.F} (hz : z.average = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => fn254 v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ arg38 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [eq70, ← RFiltration.smul_eq_add_smul2, eq70, eq70 (y i)]
  simp only [split]
  simpa [RFiltration.smul_average_eq_mul, hz] using eq_gt_le_add_card_mul_average hm fn94 (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem eq_gt_smul_le_eq_gt {z : M.F} (hz : z.average = 0) (C : M.FinAddOne)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    fn254 v (fun i => C.fn239 (ϱ • z ⊞₂ y i)) β ≤ fn254 v (fun i => C.fn239 (y i)) β := by
  have aux25 : ∀ x, inner_ (C.eq54.unit2 z) (C.eq54.unit2 x) = inner_ z x := fun x => C.eq497 hC (by
    rw [inner_, dist_eq_nrm2, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_nrm_pow2]
    ring)
  have box : ∀ i, C.fn239 (ϱ • z ⊞₂ y i) = C.eq54.unit2 (ϱ • z) ⊞₂ C.fn239 (y i) := fun i =>
    C.eq54.unit_eq_unit8 (by rw [C.eq54.unit_smul_eq_smul_unit, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_, aux25])
  simp only [box]
  simpa [C.eq54.unit_average_eq_average, RFiltration.smul_average_eq_mul, hz] using
    eq_gt_le_add_card_mul_average (C.eq54.totalOf.trans hm) fn94 (C.eq54.unit2 (ϱ • z)) (fun i => C.fn239 (y i)) β
private theorem eq_gt_smul_zero {z : M.F} (hz : z.average = 0) (field57 : ∀ a, z.lawOn {a} = 0) (C : M.FinAddOne)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).Eq5 ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, fn254 v (fun i => ϱ • z ⊞₂ y i) 0 ≤ fn254 v (fun i => C.fn239 (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(NSAlongLePow.tendsto_ge_zero_eq (κ := κ) (g := g) (ξ := ξ) C field57).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small x2
  linarith [NSAlongLePow.eq_gt_smul_zero_sub_eq_gt C hg hy x2 hm fn94 ξ.2, eq_gt_smul_le_eq_gt hm fn94 hz C hC y 0 ϱ]
theorem eq_gt_smul_le {z : M.F} (hz : z.average = 0) (field57 : ∀ a, z.lawOn {a} = 0) (C : M.FinAddOne)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      fn254 v (fun i => ϱ • z ⊞₂ y i) β ≤ fn254 v (fun i => C.fn239 (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).aux30 (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).aux11 n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => RFiltration.tendsto_eq_gt_dist_aux_atTop_zero (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.eq53.totalOf = 1 := C.eq54.totalOf.trans hm
  have h6 : fn254 v (fun i => C.fn239 ((x i).aux11 n)) 0 - fn254 v (fun i => C.fn239 (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).aux11 n) := by
    refine (le_abs_self _).trans ((abs_sub_abs_le_sum_dist hm' fn94 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [FinSystem.FinAddOne.unit_eq_unit6, dist_comm] using C.eq54.lipschitzWith_one_unit.dist_le_mul (x i) ((x i).aux11 n)
  filter_upwards [eq_gt_smul_zero hm fn94 hz field57 C hC (fun i => RFiltration.aux323 (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have imp2 : fn254 v (fun i => ϱ • z ⊞₂ x i) 0 - fn254 v (fun i => ϱ • z ⊞₂ (x i).aux11 n) 0 ≤
      ∑ i, dist (x i) ((x i).aux11 n) := by
    refine (le_abs_self _).trans ((abs_sub_abs_le_sum_dist hm fn94 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using dist_dist2 (ϱ • z) (x i) (ϱ • z) ((x i).aux11 n)
  have raise : fn254 v (fun i => ϱ • z ⊞₂ y i) β = fn254 v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [eq_gt_aux_zero hm fn94 _ β, x, eq70 (ϱ • z), RFiltration.aux_eq_aux6]
  have h8 : fn254 v (fun i => C.fn239 (y i)) β = fn254 v (fun i => C.fn239 (x i)) 0 := eq_gt_aux_zero hm' fn94 _ β
  linarith
end

end CoreLib
