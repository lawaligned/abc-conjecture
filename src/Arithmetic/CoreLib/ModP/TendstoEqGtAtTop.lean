module

public import Arithmetic.CoreLib.ModP.Lemmas17
public import Arithmetic.CoreLib.ModP.NeImpOpposite
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtEqGtFrobLimitEq
import Arithmetic.CoreLib.ModP.DistGeZeroPowSmulFrobLimitMap

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem SpecialLinearGroupFinImp.frobLimit_map_ptEmb_eq_gt_smul_defMul (S : SpecialLinearGroupFinImp M) {m : ℕ} (hS : S.toImpIdemMulEqNe.Pred23 m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → bool2 M) (hy : ∀ v ∈ C, ∀ a, S.Pred ((y (ptEmb p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (ptEmb p v) = ω v) (s : OnePoint (ZMod p)) :
    frobLimit p (C.map (ptEmb p)) (fun v => w v • S.defMulAddField v ⊞₂ y v) (ptEmb p s) =
      fn88 C ω • S.defMulAddField (ptEmb p (abbrevFinsetOnePoint C ω s)) ⊞₂ frobLimit p (C.map (ptEmb p)) y (ptEmb p s) :=
  NSAux8.frobLimit_map_ptEmb_eq_gt_smul_defMul p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_eq_gt_atTop {O : ℕ → subUnitAbbrev M} (hO : Tendsto (fun n => FinSystem.dimOf (O n)) atTop (𝓝 0)) {F : subUnitAbbrev M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, FinSystem.dimOf O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem SpecialLinearGroupFinImp.frobLimit_eq_eq_gt (S : SpecialLinearGroupFinImp M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → bool2 M) (hy : ∀ v ∈ C, ∀ a, S.Pred ((y (ptEmb p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (ptEmb p v) = ω v) (s : OnePoint (ZMod p)) :
    frobLimit p (C.map (ptEmb p)) (fun v => w v • S.defMulAddField v ⊞₂ y v) (ptEmb p s) =
      fn88 C ω • S.defMulAddField (ptEmb p (abbrevFinsetOnePoint C ω s)) ⊞₂ frobLimit p (C.map (ptEmb p)) y (ptEmb p s) := by
  choose O m predPred short h₁ h₂ using fun n : ℕ => S.and_and4 (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => FinSystem.dimOf (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => FinSystem.zero_le_dimOf _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = fn88 C ω • S.defMulAddField (ptEmb p (abbrevFinsetOnePoint C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, frobLimit p (C.map (ptEmb p))
      (fun v => theoremSubUnit ⊤ (O n) le_top (w v • S.defMulAddField v) ⊞₂ theoremSubUnit ⊤ (O n) le_top (y v)) (ptEmb p s) =
      theoremSubUnit ⊤ (O n) le_top x ⊞₂ frobLimit p (C.map (ptEmb p)) (fun v => theoremSubUnit ⊤ (O n) le_top (y v)) (ptEmb p s) := fun n => by
    obtain ⟨S', bdd, defMulAddField, keep⟩ := S.aux420 (predPred n) (h₁ n) (h₂ n)
    simp only [hx, theoremSub_smul_eq_smul, ← defMulAddField]
    exact S'.frobLimit_map_ptEmb_eq_gt_smul_defMul p bdd C _ (fun v fn94 a => keep _ (hy v fn94 a)) ω w hw s
  rw [← hx]
  generalize C.map (ptEmb (K := K) p) = N, ptEmb (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.defMulAddField v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_eq_gt_atTop hO (F := fun O => dist (frobLimit p N z t) (x ⊞₂ frobLimit p N y t) -
    dist (theoremSubUnit ⊤ O le_top (frobLimit p N z t)) (theoremSubUnit ⊤ O le_top (x ⊞₂ frobLimit p N y t)))
    (fun O => sub_nonneg.2 (dist_theoremSub_le_dist _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using dist_le_dist_theoremSub _ _ hε
  have e₁ := tendsto_eq_gt_atTop hO (fun _ => dist_nonneg) (dist_frobLimit_eq_gt p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_eq_gt_atTop hO (fun _ => dist_nonneg) (dist_theoremSub_top_le_top (w v • S.defMulAddField v) (y v))
  have e₃ := tendsto_eq_gt_atTop hO (fun _ => dist_nonneg) (dist_frobLimit_eq_gt p N y t)
  have e₄ := tendsto_eq_gt_atTop hO (fun _ => dist_nonneg) (dist_theoremSub_top_le_top x (frobLimit p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have subLe := dist_frobLimit_le_sum_mem_dist p N (fun v => theoremSubUnit ⊤ (O n) le_top (z v))
    (fun v => theoremSubUnit ⊤ (O n) le_top (w v • S.defMulAddField v) ⊞₂ theoremSubUnit ⊤ (O n) le_top (y v)) t
  have box := NSAux8.dist_le_dist3 (theoremSubUnit ⊤ (O n) le_top x) (frobLimit p N (fun v => theoremSubUnit ⊤ (O n) le_top (y v)) t)
    (theoremSubUnit ⊤ (O n) le_top (frobLimit p N y t))
  rw [quot] at subLe
  have t₁ := dist_triangle_left (theoremSubUnit ⊤ (O n) le_top (frobLimit p N z t)) (theoremSubUnit ⊤ (O n) le_top (x ⊞₂ frobLimit p N y t))
    (frobLimit p N (fun v => theoremSubUnit ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (frobLimit p N (fun v => theoremSubUnit ⊤ (O n) le_top (z v)) t)
    (theoremSubUnit ⊤ (O n) le_top (x ⊞₂ frobLimit p N y t)) (theoremSubUnit ⊤ (O n) le_top x ⊞₂ theoremSubUnit ⊤ (O n) le_top (frobLimit p N y t))
  have t₃ := dist_triangle (frobLimit p N (fun v => theoremSubUnit ⊤ (O n) le_top (z v)) t)
    (theoremSubUnit ⊤ (O n) le_top x ⊞₂ frobLimit p N (fun v => theoremSubUnit ⊤ (O n) le_top (y v)) t)
    (theoremSubUnit ⊤ (O n) le_top x ⊞₂ theoremSubUnit ⊤ (O n) le_top (frobLimit p N y t))
  subst hz
  linarith
end CoreLib.ModP
