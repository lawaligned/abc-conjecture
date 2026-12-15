module

public import Arithmetic.CoreLib.ModP.FrobLimitEqFrobLimit
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStruct4
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Pred8
variable (p : ℕ) [Fact p.Prime]

theorem zero_pow_ne_zero (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_eq_gt_pow : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def fn225 (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • fn54 (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem smul_eq_smul21 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • fn225 p f z = fn54 (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (zero_pow_ne_zero p f) _

theorem integralIn_ge_zero_pow (f : ℕ) (z : M.F) : IntegralIn ((p : ℝ≥0) ^ f • fn225 p f z) (p ^ f * f) :=
  smul_eq_smul21 p f z ▸ integralIn10 _ _

theorem dist_le_sqrt_totalOf_div_add_dist (f : ℕ) (z : M.F) : dist (fn225 p f z) z ≤ √M.totalOf / p ^ f + dist z (z.aux11 f) := by
  have round : dist (fn225 p f z) (z.aux11 f) ≤ √M.totalOf / p ^ f := by
    have imp2 := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.aux11 f)
    conv_lhs => rw [← inv_smul_smul₀ (zero_pow_ne_zero p f) (z.aux11 f)]
    rw [fn225, MetricCone.dist_smul_eq_mul_dist, fn54, Nat.cast_mul, Nat.cast_pow, RFiltration.smul_aux_mul_eq (zero_pow_ne_zero p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact imp2.trans_eq (one_mul _)
  linarith [dist_triangle_right (fn225 p f z) z (z.aux11 f)]

theorem tendsto_atTop4 (z : M.F) : Tendsto (fun f => fn225 p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_le_sqrt_totalOf_div_add_dist p f z) ?_)
  simpa using ((tendsto_eq_gt_pow p).const_div_atTop √M.totalOf).add (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero z)

theorem step_mem2 {𝒟 : Set (subUnitAbbrev M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (fn225 p f z).step a ∈ 𝒟 := by
  rw [fn225, RFiltration.smul_step_step (inv_ne_zero (zero_pow_ne_zero p f)), fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le,
    RFiltration.smul_step_step (zero_pow_ne_zero p f)]
  split_ifs
  exacts [top, hz _, bot]
end Pred8

section Node
omit [Field K]
def fn144 (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem aux277 (N : Finset (OnePoint K)) (v : Fin N.card) : fn144 N v ∈ N := (N.equivFin.symm v).2

theorem eq_eq7 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, fn144 N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [fn144]⟩

theorem sum_eq_sum_mem2 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (fn144 N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem ptMatrix_ptMatrix {a b : OnePoint K} (h : a ≠ b) :
    ptMatrix a 0 0 * ptMatrix b 0 1 ≠ ptMatrix a 0 1 * ptMatrix b 0 0 := by
  cases a <;> cases b <;> simp_all [ptMatrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure Struct61 (f : ℕ) (y : OnePoint K → bool2 M) (D : Data2 M N.card) : Prop where
  g : D.g = fun v => ptMatrix (fn21 p f (fn144 N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (fn144 N v)
  fib : ∀ s, D.eqGtTheoremPred.eq20 (pointOf (fn21 p f s)) = (p : ℝ≥0) ^ f • frobLimit p N y s

theorem struct13 (f : ℕ) {y : OnePoint K → bool2 M} (hy : ∀ v ∈ N, ∃ R, IntegralIn ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, Struct61 p N f y D := by
  classical
  choose R hR using fun v => hy _ (aux277 N v)
  have inj : Function.Injective fun v => fn21 p f (fn144 N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((Struct34.frobIter K p).eq196 f) h))
  let D : Data2 M N.card :=
    { g v := ptMatrix (fn21 p f (fn144 N v))
      det v := by rw [ptMatrix_det_eq_one]; exact one_ne_zero
      field16 _ _ h := ptMatrix_ptMatrix (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (fn144 N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← frobLimit_image_eq_gt p N y s f]
  refine (frobLimit_eq_pointOf p _ _ _ D (fun v => fn21 p f (fn144 N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (ptMatrix_zero_mul_pointOf _ _).2 rfl) fun v => by rw [Struct34.eq196]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := eq_eq7 hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (aux277 N v)

theorem struct_eq_gt2 (f : ℕ) (z : OnePoint K → bool2 M) : ∃ D, Struct61 p N f (fun v => fn225 p f (z v)) D :=
  struct13 p N f fun v _ => ⟨_, integralIn_ge_zero_pow p f (z v)⟩

theorem tendsto_eq_gt_frobLimit {y : ℕ → OnePoint K → bool2 M} {z : OnePoint K → bool2 M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => frobLimit p N (y f) s) atTop (𝓝 (frobLimit p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_frobLimit_le_sum_mem_dist p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v fn94 => tendsto_iff_dist_tendsto_zero.1 (h v fn94)

theorem tendsto_eq_gt_frobLimit_eq_gt_atTop (z : OnePoint K → bool2 M) (s : OnePoint K) :
    Tendsto (fun f => frobLimit p N (fun v => fn225 p f (z v)) s) atTop (𝓝 (frobLimit p N z s)) :=
  tendsto_eq_gt_frobLimit p N (fun v _ => tendsto_atTop4 p (z v)) s

theorem frobLimit_step_mem {𝒟 : Set (subUnitAbbrev M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : ModularVal.absExistsZero 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data2 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.eqGtTheoremPred.eq20 q).step a ∈ 𝒟)
    {z : OnePoint K → bool2 M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (frobLimit p N z s).step a ∈ 𝒟 := by
  refine (RFiltration.isClosed_rFiltration_abs_step_mem closed).mem_of_tendsto (tendsto_eq_gt_frobLimit_eq_gt_atTop p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := struct_eq_gt2 p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, RFiltration.smul_step_step (zero_pow_ne_zero p f)]
    exact step_mem2 p top bot (hz _ (aux277 N v)) f _
  rw [← inv_smul_smul₀ (zero_pow_ne_zero p f) (frobLimit p N _ s), ← hD.fib, RFiltration.smul_step_step (inv_ne_zero (zero_pow_ne_zero p f))]
  exact fib D steps _ (ne_zero34 _) _
end CoreLib.ModP.NSStruct4
