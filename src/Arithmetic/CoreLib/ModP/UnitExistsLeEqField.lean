module

public import Arithmetic.CoreLib.ModP.FinrankZModAdd
public import Arithmetic.CoreLib.ModP.ISupAlongEqGtStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDependsOnRV
open MetricCone Convexity Module
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {G : OmegaImpZMod W j} (T : FinSystemZeroFbar (theoremUnitEq W j) (one8 G))

def fn270 (finOptionFin : Submodule (ZMod p) (Vec p)) : T.N.F := T.low (one9 G finOptionFin)
def field40 (d₀ : ℕ) (finOptionFin : Submodule (ZMod p) (Vec p)) : T.N.F := T.eq53.unit2 (one9 G finOptionFin d₀)
def oneVariableIsDense (D : ImpGeZeroImpOmega W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.eq53.unit2 (bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀)

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) (hG : And3 D η l j G)
  {finOptionFin arg68 : Submodule (ZMod p) (Vec p)} {d₀ : ℕ}
include h hG

private theorem pred_field_firstCoords_oneVariable_of_opposite (d₀ : ℕ) : RFiltration.Opposite (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) ∧
    (∀ u, RFiltration.Pred64 (oneFirstCoordsDef G d₀) (bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) u →
      RFiltration.Pred64 (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) (T.eq53.unit2 u)) ∧
    ∀ x, And2 (one8 G) x → (∀ᶠ d in atTop, RFiltration.Pred64 (oneFirstCoordsDef G d₀) (bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) (x d)) →
      RFiltration.Pred64 (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) (T.low x) :=
  T.pred_unit_low (pred_oneFirst_bigSum_add h hG (within_one d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    one_bot_eq_one h hG ▸ aux377 h hG bot_le hd)
theorem opposite_field_firstCoords_oneVariable (d₀ : ℕ) : RFiltration.Opposite (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) := (pred_field_firstCoords_oneVariable_of_opposite T h hG d₀).1
theorem pred_field_firstCoords_oneVariable_field (hB : finOptionFin ≤ firstCoords p d₀) : RFiltration.Pred64 (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) (field40 T d₀ finOptionFin) :=
  (pred_field_firstCoords_oneVariable_of_opposite T h hG d₀).2.1 _ (aux377 h hG hB le_rfl)
theorem pred_field_firstCoords_oneVariable (hB : finOptionFin ≤ firstCoords p d₀) : RFiltration.Pred64 (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) (fn270 T finOptionFin) :=
  (pred_field_firstCoords_oneVariable_of_opposite T h hG d₀).2.2 _ (and_one_finOption h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => aux377 h hG hB hd)
private theorem aux482 (d₀ : ℕ) : oneVariableIsDense T D η l d₀ ⊞₂ field40 T d₀ (firstCoords p d₀) = 0 := (eq70 _ _).trans (opposite_field_firstCoords_oneVariable T h hG d₀)
private theorem struct61 {x : T.N.F} (k : RFiltration.Pred64 (field40 T d₀ (firstCoords p d₀)) (oneVariableIsDense T D η l d₀) x) :
    MetricCone.Struct39 (oneVariableIsDense T D η l d₀) (field40 T d₀ (firstCoords p d₀)) x := MetricCone.Struct39.symm (((opposite_field_firstCoords_oneVariable T h hG d₀).eq_pred_iff _).1 k)

theorem unit_one_finOption_bigSum (hB : finOptionFin ≤ firstCoords p d₀) :
    T.eq53.unit2 (one9 G finOptionFin d₀ ⊞₂ bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) = field40 T d₀ finOptionFin ⊞₂ oneVariableIsDense T D η l d₀ :=
  (T.dist_unit_eq_dist_and_unit_eq ((eventually_ge_atTop d₀).mono fun _ hd => one_bot_eq_one h hG ▸ inner__one_finOption_one_bigSum_one_eq h hG bot_le hB hd)).2
theorem unit_existsLe_eq_field {φ : Covec p} (hφ : IsFinCovec p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.eq53.unit2 (existsLeImp D η l G φ) = field40 T d₀ (LinearMap.ker φ ⊓ firstCoords p d₀) ⊞₂ oneVariableIsDense T D η l d₀ := by
  rw [existsLe_eq_kerFirst_one h hG hφ hd, kerFirstCoordsDef, unit_one_finOption_bigSum T h hG inf_le_right]

theorem bot_eq_zero4 : fn270 T ⊥ = 0 := by
  rw [fn270, show one9 G ⊥ = one8 G from funext fun _ => one_bot_eq_one h hG, T.low_eq_zero]
theorem finOption_average_eq_zero (hB : finOptionFin ≤ firstCoords p d₀) : (fn270 T finOptionFin).average = 0 :=
  T.low_average_eq (and_one_finOption h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← one_bot_eq_one h hG, (zero_le_inner__one_of_inPolar_one h hG (hB.trans (firstCoords_le_firstCoords hd))).1.average, (zero_le_inner__one_of_inPolar_one h hG bot_le).1.average, sub_zero])
theorem dist_finOption_pow_eq (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) : dist (fn270 T finOptionFin) (fn270 T arg68) ^ 2 = finrankZModAdd finOptionFin arg68 := by
  rw [fn270, fn270, T.dist_eq2 (and_one_finOption h hG hB) (and_one_finOption h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨inner__one_finOption_one_eq_inner__one h hG (hB.trans (firstCoords_le_firstCoords hd)) (hB'.trans (firstCoords_le_firstCoords hd)),
      dist_one_finOption_one h hG (hB.trans (firstCoords_le_firstCoords hd)) (hB'.trans (firstCoords_le_firstCoords hd))⟩), Real.sq_sqrt (zero_le_finrankZ_finOption hB hB')]
theorem inner__finOption_eq_zero (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (h6 : finOptionFin ⊓ arg68 = ⊥) : inner_ (fn270 T finOptionFin) (fn270 T arg68) = 0 := by
  rw [inner_, nrm, nrm, ← bot_eq_zero4 T h hG, dist_finOption_pow_eq T h hG hB bot_le, dist_finOption_pow_eq T h hG hB' bot_le, dist_finOption_pow_eq T h hG hB hB']
  rw [finrankZModAdd, finrankZModAdd, finrankZModAdd, h6, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem finOption_eq_finOption (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (h6 : finOptionFin ⊓ arg68 = ⊥) :
    fn270 T finOptionFin ⊞₂ fn270 T arg68 = fn270 T (finOptionFin ⊔ arg68) :=
  T.eq280 (and_one_finOption h hG hB) (and_one_finOption h hG hB') (and_one_finOption h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨inner__one_finOption_one_eq_inner__one h hG (hB.trans (firstCoords_le_firstCoords hd)) (hB'.trans (firstCoords_le_firstCoords hd)), by
      rw [(inner__one_finOption_one_eq_mul_logRatio h hG (hB.trans (firstCoords_le_firstCoords hd)) (hB'.trans (firstCoords_le_firstCoords hd))).2, h6, one_bot_eq_one h hG]⟩)

theorem finOption_field_eq_field (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (h6 : finOptionFin ⊓ arg68 = ⊥) :
    fn270 T finOptionFin ⊞₂ field40 T d₀ arg68 = field40 T d₀ (finOptionFin ⊔ arg68) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => one_finOption_one_eq h hG hB hB' h6 hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [fn270, field40, T.low_unit_eq_low (and_one_finOption h hG hB) ((and_eq_gt _ _).congr e) (ev.mono fun _ hd => hd.2), field40, T.unitEqLow,
    T.low_eq_low2 (and_eq_gt _ _) e]
theorem opposite_finOption_field_oneVariable (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (h6 : finOptionFin ⊓ arg68 = ⊥) (sup : finOptionFin ⊔ arg68 = firstCoords p d₀) :
    RFiltration.Opposite (fn270 T finOptionFin) (field40 T d₀ arg68 ⊞₂ oneVariableIsDense T D η l d₀) := by
  rw [RFiltration.Opposite, ← MetricCone.Struct39.eq520 (aux482 T h hG d₀) (struct61 T h hG (pred_field_firstCoords_oneVariable T h hG hB))
    (struct61 T h hG (pred_field_firstCoords_oneVariable_field T h hG hB')), finOption_field_eq_field T h hG hB hB' h6, sup]
  exact opposite_field_firstCoords_oneVariable T h hG d₀
theorem zero_le_inner__finOption (hB : finOptionFin ≤ arg68) (hB' : arg68 ≤ firstCoords p d₀) :
    0 ≤ inner_ (fn270 T finOptionFin) (field40 T d₀ arg68 ⊞₂ oneVariableIsDense T D η l d₀) := by
  rw [← unit_one_finOption_bigSum T h hG hB']
  refine T.le_inner__low_unit (and_one_finOption h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← one_bot_eq_one h hG, inner__one_finOption_one h hG hB hB' hd, inner__one_finOption_one h hG bot_le hB' hd, sub_zero]

private theorem dist_field_finOption_field (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) :
    dist (field40 T d₀ finOptionFin) (field40 T d₀ arg68) = dist (one9 G finOptionFin d₀) (one9 G arg68 d₀) ∧
      T.eq53.unit2 (one9 G finOptionFin d₀ ⊞₂ one9 G arg68 d₀) = field40 T d₀ finOptionFin ⊞₂ field40 T d₀ arg68 :=
  T.dist_unit_eq_dist_and_unit_eq ((eventually_ge_atTop d₀).mono fun _ hd => inner__one_finOption_one2 h hG hB hB' hd)
theorem dist_field_finOption_oneVariable (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) :
    dist (field40 T d₀ finOptionFin ⊞₂ oneVariableIsDense T D η l d₀) (field40 T d₀ arg68 ⊞₂ oneVariableIsDense T D η l d₀) ^ 2 = finrankZModAdd finOptionFin arg68 := by
  rw [MetricCone.Struct39.dist_dist2 (aux482 T h hG d₀) (struct61 T h hG (pred_field_firstCoords_oneVariable_field T h hG hB)) (struct61 T h hG (pred_field_firstCoords_oneVariable_field T h hG hB')),
    (dist_field_finOption_field T h hG hB hB').1, dist_one_finOption_one h hG hB hB', Real.sq_sqrt (zero_le_finrankZ_finOption hB hB')]
theorem inner__field_finOption_oneVariable (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (sup : finOptionFin ⊔ arg68 = firstCoords p d₀) :
    inner_ (field40 T d₀ finOptionFin ⊞₂ oneVariableIsDense T D η l d₀) (field40 T d₀ arg68 ⊞₂ oneVariableIsDense T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) finOptionFin := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) arg68 := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq finOptionFin arg68)
  have zero : field40 T d₀ (firstCoords p d₀) ⊞₂ oneVariableIsDense T D η l d₀ = 0 := opposite_field_firstCoords_oneVariable T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [inner_, nrm, nrm, ← zero, dist_field_finOption_oneVariable T h hG hB le_rfl, dist_field_finOption_oneVariable T h hG hB' le_rfl, dist_field_finOption_oneVariable T h hG hB hB', finrankZModAdd, finrankZModAdd,
    finrankZModAdd, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem field_finOption_oneVariable_field (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) :
    (field40 T d₀ finOptionFin ⊞₂ oneVariableIsDense T D η l d₀) ⊞₂ (field40 T d₀ arg68 ⊞₂ oneVariableIsDense T D η l d₀) =
      T.eq53.unit2 (one9 G (finOptionFin ⊔ arg68) d₀ ⊞₂ one9 G (finOptionFin ⊓ arg68) d₀) ⊞₂ oneVariableIsDense T D η l d₀ ⊞₂ oneVariableIsDense T D η l d₀ := by
  have o := aux482 T h hG d₀
  have k := struct61 T h hG (pred_field_firstCoords_oneVariable_field T h hG hB)
  have k' := struct61 T h hG (pred_field_firstCoords_oneVariable_field T h hG hB')
  rw [← MetricCone.Struct39.eq520 o (k.box o (struct50 o)) k', eq70 _ (field40 T d₀ arg68), ← MetricCone.Struct39.eq520 o k' k,
    eq70 (field40 T d₀ arg68), ← (dist_field_finOption_field T h hG hB hB').2, (inner__one_finOption_one_eq_mul_logRatio h hG hB hB').2]

end CoreLib.ModP.NSDependsOnRV
