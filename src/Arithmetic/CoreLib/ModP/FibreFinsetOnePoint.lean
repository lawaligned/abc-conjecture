module

public import Arithmetic.CoreLib.ModP.NeImpOpposite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFibreFinsetOne
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure FibreFinsetOnePoint (L : OnePoint K → bool2 M) (Y : Set (bool2 M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → bool2 M), (∀ v ∈ C, y (ptEmb p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (ptEmb p v) = ω v) → ∀ s,
      frobLimit p (C.map (ptEmb p)) (fun v => w v • L v ⊞₂ y v) (ptEmb p s) =
        fn88 C ω • L (ptEmb p (abbrevFinsetOnePoint C ω s)) ⊞₂ frobLimit p (C.map (ptEmb p)) y (ptEmb p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → Struct39 (L (ptEmb p s)) (L (ptEmb p s')) y

structure Struct40 (L : OnePoint K → bool2 M) (Y : Set (bool2 M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → bool2 M), (∀ v ∈ C, y (ptEmb p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (ptEmb p v) = ω v) → ∀ s,
      dist (frobLimit p (C.map (ptEmb p)) (fun v => w v • L v ⊞₂ y v) (ptEmb p s))
        (fn88 C ω • L (ptEmb p (abbrevFinsetOnePoint C ω s)) ⊞₂ frobLimit p (C.map (ptEmb p)) y (ptEmb p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + fn88 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |inner_ y (L (ptEmb p s)) + inner_ y (L (ptEmb p s'))| ≤ 2 * nrm y * ε

private theorem le_zero4 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem FibreFinsetOnePoint.aux423 {L : OnePoint K → bool2 M} {Y : Set (bool2 M)} (h : ∀ ε > 0, Struct40 p L Y ε) : FibreFinsetOnePoint p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (le_zero4 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (le_zero4 fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem FibreFinsetOnePoint.approx {L L' : OnePoint K → bool2 M} {Y : Set (bool2 M)} {ε : ℝ} (h : FibreFinsetOnePoint p L' Y)
    (imp2 : ∀ s, dist (L' (ptEmb p s)) (L (ptEmb p s)) ≤ ε) : Struct40 p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (ptEmb p v) ⊞₂ z) (a • L (ptEmb p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (dist_dist2 _ _ _ _).trans (by rw [dist_self, add_zero, MetricCone.dist_smul_eq_mul_dist]; gcongr; exact imp2 v)
    have subLe := dist_frobLimit_le_sum_mem_dist p (C.map (ptEmb p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (ptEmb p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at subLe
    refine (dist_triangle_left _ _ _).trans (add_le_add (subLe.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v fn94 => hw v fn94 ▸ box _ _ _
  par y hy s s' ne := by
    have subLe : ∀ v, |inner_ y (L' (ptEmb p v)) - inner_ y (L (ptEmb p v))| ≤ nrm y * ε := fun v =>
      (abs_inner__sub_inner_ _ _ _).trans (mul_le_mul_of_nonneg_left (imp2 v) (zero_le_nrm y))
    have zero : inner_ y (L' (ptEmb p s)) + inner_ y (L' (ptEmb p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (subLe s), abs_le.1 (subLe s')]

theorem Struct40.struct44 {M' : FinSystem.{0} K} {φ : M.toLatticeSystem.Hom M'.toLatticeSystem}
    {hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A} {L : OnePoint K → bool2 M} {Y : Set (bool2 M)}
    {ε : ℝ} (h : Struct40 p (fun v => FinSystem.fn101 φ hφ (L v)) (FinSystem.fn101 φ hφ '' Y) ε) : Struct40 p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (FinSystem.isometry4 φ hφ).dist_eq]
    simp only [← frobLimit_eq_gt_eq2, FinSystem.eq551, FinSystem.smul_eq_smul42]
    exact h.fibre C _ (fun v fn94 => ⟨_, hy v fn94, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [FinSystem.inner__eq_inner_14, FinSystem.inner__eq_inner_14, nrm, ← FinSystem.zero_eq_zero29 φ hφ, (FinSystem.isometry4 φ hφ).dist_eq] at this

theorem FibreFinsetOnePoint.mono {L : OnePoint K → bool2 M} {Y Y' : Set (bool2 M)} (h : FibreFinsetOnePoint p L Y) (le : Y' ⊆ Y) : FibreFinsetOnePoint p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v fn94 => le (hy v fn94), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem eq_gt_pow_mul (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    fn88 C (fun v => p ^ j * ω v) = p ^ j * fn88 C ω ∧
      (0 < fn88 C ω → abbrevFinsetOnePoint C (fun v => p ^ j * ω v) = abbrevFinsetOnePoint C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨field32, line⟩ := eq_gt_mul_eq_mul_and_zero C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [field32, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem FibreFinsetOnePoint.fibreFinset_eq_gt_ge {L : OnePoint K → bool2 M} {Y : Set (bool2 M)} (h : FibreFinsetOnePoint p L Y) (j : ℕ) :
    FibreFinsetOnePoint p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨field32, line⟩ := eq_gt_pow_mul C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at field32 line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v fn94 => by rw [hw v fn94]) s, field32, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (fn88 C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, MetricCone.zero_ge_zero_smul, MetricCone.zero_ge_zero_smul]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).smul8 _
end CoreLib.ModP.NSFibreFinsetOne
