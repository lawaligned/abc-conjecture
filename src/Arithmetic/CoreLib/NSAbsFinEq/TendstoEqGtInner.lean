module

public import Arithmetic.CoreLib.NSAbsFinEq.DefEqGtPushforwardEq
public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform
public import Arithmetic.CoreLib.NSAbsFinEq.SingleEqCompOnly
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAux19
open MetricCone
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux493 {w₁ w₂ v₁ v₂ : S.Pred55} (h : S.Eq7 w₁ w₂) (h' : S.Eq7 v₁ v₂) :
    S.Eq7 (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((MetricCone.dist_dist2 _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem eq_gt_eq_gt4 {Z : Unit → impOmegaImp} {E E'} (h : R.IsUniformEqGtAnd Z E) (h' : R.IsUniformEqGtAnd Z E') (a) :
    S.Eq7 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ModP.H fun ω => E p () ω - E' p () ω)) =o[R.comapEqGtOneDef] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendsto_eq_gt_eq_gt_sub_comapEq h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.comapEqGtOneDef).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.addFintype, h.1, h'.1] with p hζ hE x2
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (isUniform15 hE) (isUniform15 x2)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → Omega → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_eq_gt_inner_ (hE : ∀ᶠ p in R.comapEqGtOneDef, IsUniform fun ω α => E p α ω) (a b) :
    Tendsto (fun p => MetricCone.inner_ (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.comapEqGtOneDef
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * eqMin σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * eqMin σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * eqMin σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, eqMin_eq_eqMin_one σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.tendstoEqGtImpDiv.comp R.tendsto_comapEq_filter).const_mul _).congr' ?_
  filter_upwards [S.addFintype, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.imp4 p.1), mul_div_assoc, Function.comp_apply]

theorem zero_lt_lam : ∀ᶠ p in R.comapEqGtOneDef, (0 : ℝ) < S.lam p.1 :=
  (R.tendsto_comapEq_filter.eventually (NSAbsDivLam.one_le_lam S)).mono fun _ h => one_pos.trans_le h

theorem nrm_le_mul_lam (hE : ∀ᶠ p in R.comapEqGtOneDef, IsUniform fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.comapEqGtOneDef, MetricCone.nrm (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * eqMin σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendsto_eq_gt_inner_ hE a a).eventually_le_const (lt_add_one _), zero_lt_lam (S := S)] with p hp pos
  rw [MetricCone.inner__eq_nrm_pow2, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem one_one4 {y : ℕ → S.A.M.F} (adm : S.And2 y) (hE : ∀ᶠ p in R.comapEqGtOneDef, IsUniform fun ω α => E p α ω) {a}
    (imp2 : S.Eq7 (fun p => S.A.pushforwardEqRes p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.Struct41 y x.1 := by
  obtain ⟨c, hc⟩ := nrm_le_mul_lam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.eq103 ⟨1 + c, by
    filter_upwards [aux144 (hc.and (imp2.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← GlobalSystem.nrm_pushforwardEq_eq_nrm P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.struct2 fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [aux144 ((S.addFintype.and hE).and
    ((hc.and (imp2.def (show 0 < ε / 3 by positivity))).and (zero_lt_lam (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := dist_aux_mul_le hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := dist_aux_le_mul (S.A.pushforwardEqRes P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [RFiltration.dist_aux_eq_dist (GlobalSystem.pushforwardEq_lawOn_eq_lawOn P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end CoreLib.NSAbsFinEq.NSAux19
