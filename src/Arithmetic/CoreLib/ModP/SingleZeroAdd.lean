module

public import Arithmetic.CoreLib.ModP.IsUniformFinEqGtPDigitCompOneImports
public import Arithmetic.CoreLib.ModP.StructAndNN
public import Arithmetic.CoreLib.ModP.SmulEqPermute

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLineZeroEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

theorem bigSum_eq2 {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] (u : ℕ → X) :
    bigSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [bigSum, e, eq70]
abbrev singleZeroAdd (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem singleZero_eq_mem_zero (ϱ : ℝ≥0) (i : ℕ) : singleZeroAdd ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev fn300 (g : fn85 p j) (s : OnePoint (ZMod p)) : Vec p := absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) s
abbrev fn220 (q y : OmegaImpZMod W (j + 1)) (g : fn85 p j) : OnePoint (ZMod p) → W.M.F := fn225 q y (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))
theorem ne_zero44 (g : fn85 p j) (s) : fn300 g s ≠ 0 := absInfty_ne_zero4 (absEq_absEq g) s
theorem AtTopAndInner_.mem_closureAbs2 {g : fn85 p j} {β} {u : W.M.F} (hu : AtTopAndInner_ G g β u) : u ∈ closureAbsExistsTheoremModPSystem G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G)
abbrev V' (g : fn85 p j) : O.T.N.F := O.G' (absEqGt g 0) ⊞₂ O.G' (absEqGt g 1)
abbrev Pred51 (g : fn85 p j) : O.T.N.F → Prop := StructAndStruct (O.G' (absEqGt g 0)) (O.lowEqGt g 0) (O.G' (absEqGt g 1)) (O.lowEqGt g 1)
include h hG
theorem eqv_add_one : Eqv (G.up (j + 1)) := (hG.bigSum_eq_gt_lt h j.le_succ).1.eqv
theorem one_one2 (g : fn85 p j) : Struct56 (O.G' (absEqGt g 0)) (O.lowEqGt g 0) (O.G' (absEqGt g 1)) (O.lowEqGt g 1) :=
  ⟨(O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 0).1, (O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 1).1,
    ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 0).1.eq_pred_iff _).1 ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 0).2 _ (coordIdx_evens_pred3 (eqv_add_one h hG) g)).1⟩
theorem pred74 (g : fn85 p j) {γ} (hγ : AdmissibleWt p γ) {d : Vec p} (hd : d ≠ 0) : Pred51 O g (O.Z.F γ d) :=
  ⟨((O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 0).1.eq_pred_iff _).1 (O.pred_absEq_lowEq_and h hG hγ g 0 hd).1,
    ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 1).1.eq_pred_iff _).1 (O.pred_absEq_lowEq_and h hG hγ g 1 hd).1⟩
theorem pred_one7 {y : W.M.F} (hy : ExistsSupportedInAndCoordIdxPow p j y) : Pred51 O 1 (O.eq53 y) :=
  ⟨((O.pred_absEq_lowEq_and_of_opposite_absEq h hG 1 0).1.eq_pred_iff _).1 ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG 1 0).2 _ (ExistsSupportedInAndCoordIdxPow.offPart hy 0)).1,
    ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG 1 1).1.eq_pred_iff _).1 ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG 1 1).2 _ (ExistsSupportedInAndCoordIdxPow.offPart hy 1)).1⟩
theorem lift_zero_eq_gt_smul_add_one (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_one_zero_add h hG).smul h hG ϱ
private theorem eq540 (g : fn85 p j) : V' O g = O.eq53 (bigSumEqGt G g {0, 1}) := by
  rw [bigSumEqGt, bigSum_eq2]
  exact (dist_unit_eq_dist3 h hG O.T (AtTopAndInner_.mem_closureAbs2 ((O.lift_one_zero_add h hG).atTop2 h hG g 0))
    (AtTopAndInner_.mem_closureAbs2 ((O.lift_one_zero_add h hG).atTop2 h hG g 1))).2.1.symm
theorem nrm_pow_eq_mul_logRatio (g : fn85 p j) : nrm (V' O g) ^ 2 = 2 * (j * logRatio η) := by
  have one : ∀ i, nrm (O.G' (absEqGt g i)) ^ 2 = j * logRatio η := fun i => by
    have mem := AtTopAndInner_.mem_closureAbs2 ((O.lift_one_zero_add h hG).atTop2 h hG g i)
    rw [← inner__eq_nrm_pow2, (dist_unit_eq_dist3 h hG O.T mem mem).2.2, (O.lift_one_zero_add h hG).isUniformImpInner_ _ (isUniform_linForm_absEq3 g i), NNReal.coe_one, one_mul]
  rw [nrm_pow_eq_nrm_pow_add_nrm, one, one, ((O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 0).2 _ (coordIdx_evens_pred3 (eqv_add_one h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : OmegaImpZMod W (j + 1)}
theorem atTop_singleZero_and_eq (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : fn85 p j) (s) : AtTopAndInner_ G g (singleZeroAdd ϱ) (fn220 q q' g s) ∧
    O.eq53 (fn220 q q' g s) = O.Z.F γ (fn300 g s) ⊞₂ O.Z.F γ' (fn300 g (zeroEqGt s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := lineZero g s
  have m := hq.atTop2 h hG g' 0
  have m' := hq'.atTop2 h hG g' 1
  have ind := absEq_absEq g'
  rw [fn220, fn225, ← f.line, ← f.linFormAbsEqOneEqAbsInfty]
  refine ⟨(m.box h hG m').congr h hG (evens_eq_evens h hG g' g _ _ f.span ϱ _ _ (singleZero_eq_mem_zero ϱ) (singleZero_eq_mem_zero ϱ)), ?_⟩
  rw [FinSystemVecNe.eq53, (dist_unit_eq_dist3 h hG O.T (AtTopAndInner_.mem_closureAbs2 m) (AtTopAndInner_.mem_closureAbs2 m')).2.1]
  refine (congrArg₂ _ (hq.linForm_eq_smul_mapRange h hG (ind.ne_zero 0)) (hq'.linForm_eq_smul_mapRange h hG (ind.ne_zero 1))).trans ?_
  refine ((one_one2 O h hG g').eq532 (pred74 O h hG g' hq.field44 (ind.ne_zero 0))
    (pred74 O h hG g' hq'.field44 (ind.ne_zero 1)) ϱ).trans ?_
  rw [eq540 O h hG, ← bigSum_eq_bigSum7 h hG g' g _ _ f.span, ← eq540 O h hG, fn300, fn300, ← f.mapRangeAbsEqZero, ← f.mapRangeAbsEqOne]
  rfl
theorem atTop_singleZero_eq_gt (hq : O.Lift ϱ γ q) (g : fn85 p j) (s) :
    AtTopAndInner_ G g (singleZeroAdd ϱ) (fn220 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.eq53 (fn220 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (fn300 g s) ⊞₂ ϱ • V' O g := by
  simpa only [zero_eq_zero _ (ne_zero44 g _), zero_eq] using atTop_singleZero_and_eq h hG hq (lift_zero_eq_gt_smul_add_one O h hG ϱ) g s
abbrev fn126 (O : FinSystemVecNe D η l G) (γ : ℝ → ℝ≥0) (g : fn85 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := eqGtEq5 p C fun v => O.Z.F γ (fn300 g v)
theorem pred68 (hγ : AdmissibleWt p γ) (g : fn85 p j) (C) (s) : Pred51 O g (fn126 O γ g C s) :=
  (one_one2 O h hG g).structAnd_n₀'_n₁'_eqGt (fun v _ => pred74 O h hG g hγ (ne_zero44 g v)) s
theorem eqGt_eq_gt_smul_add_one_mem (hq : O.Lift ϱ γ q) (g : fn85 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    eqGtEq5 p C (fn220 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ closureAbsExistsTheoremModPSystem G g ∧
    O.eq53 (eqGtEq5 p C (fn220 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      fn126 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (atTop_singleZero_eq_gt h hG hq g v).1
  refine ⟨AtTopAndInner_.mem_closureAbs2 (AtTopAndInner_.eq20 h hG C mem s), (eqGt_eq_gt2 h hG O.T C mem s).trans ?_⟩
  rw [eqGt_eq_eqGt8 C s fun v _ => (atTop_singleZero_eq_gt h hG hq g v).2]
  exact (one_one2 O h hG g).eqGt_eq_gt_smul3 (fun v _ => pred74 O h hG g hq.field44 (ne_zero44 g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, ExistsSupportedInAndCoordIdxPow p j (y v)) (s) :
    eqGtEq5 p C (fun v => fn220 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      eqGtEq5 p C (fn220 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ eqGtEq5 p C y s := by
  have T := one_one2 O h hG 1
  have x2 := fun v => (atTop_singleZero_eq_gt h hG hq 1 v).1
  have my := fun v fn94 => atTop_zero h hG 1 (hy v fn94)
  have h6 := fun v fn94 => (x2 v).box h hG (my v fn94)
  have x3 := fun v => pred74 O h hG 1 hq.field44 (ne_zero44 (1 : fn85 p j) v)
  have x4 := fun v fn94 => pred_one7 O h hG (hy v fn94)
  obtain ⟨mem, aux46⟩ := eqGt_eq_gt_smul_add_one_mem h hG hq 1 C s
  have mem' := AtTopAndInner_.mem_closureAbs2 (AtTopAndInner_.eq20 h hG C my s)
  have label : ∀ v ∈ C, O.eq53 (fn220 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (fn300 (1 : fn85 p j) v) ⊞₂ O.eq53 (y v) ⊞₂ ϱ • V' O 1 := fun v fn94 => by
    rw [FinSystemVecNe.eq53, (dist_unit_eq_dist3 h hG O.T (AtTopAndInner_.mem_closureAbs2 (x2 v)) (AtTopAndInner_.mem_closureAbs2 (my v fn94))).2.1, eq70,
      eq70 (O.Z.F γ _), T.eq520 (x4 v fn94) (x3 v)]
    exact congrArg _ (atTop_singleZero_eq_gt h hG hq 1 v).2
  refine dist_eq_zero.1 ((dist_unit_eq_dist3 h hG O.T (AtTopAndInner_.mem_closureAbs2 (AtTopAndInner_.eq20 h hG C h6 s))
    ((zeroZero_closureAbs_and_isClosed h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [eqGt_eq_gt2 h hG O.T C h6 s, eqGt_eq_eqGt8 C s label, T.eqGt_eq_gt_smul3 (fun v fn94 => T.structAnd_n₀'_n₁' (x3 v) (x4 v fn94)),
    (O.Z.eqGt_eq_gt_absInfty_eq_eqGt (absEq_absEq 1) hq.field44 C _ (fun v fn94 => O.isFin2 h hG (hy v fn94)) s).1,
    (dist_unit_eq_dist3 h hG O.T mem mem').2.1, eqGt_eq_gt2 h hG O.T C my s, eq70 (O.T.eq53.unit2 (eqGtEq5 p C _ s)),
    eq70 (eqGtEq5 p C _ s),
    T.eq520 (T.structAnd_n₀'_n₁'_eqGt x4 s) (pred68 h hG hq.field44 1 C s)]
  exact congrArg _ aux46.symm
private theorem nrm_pow_eq_mul_pow_mul_logRatio {g : fn85 p j} {u : W.M.F} (mem : u ∈ closureAbsExistsTheoremModPSystem G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.eq53 u = x ⊞₂ c • V' O g) (hx : Pred51 O g x) (neImpImp : ∀ i, mapRangePDigitZero (absEqGt g i) ≠ 0 → inner_ x (O.G' (absEqGt g i)) = 0) :
    nrm u ^ 2 = 2 * c ^ 2 * (j * logRatio η) + nrm x ^ 2 := by
  rw [← inner__eq_nrm_pow2, ← (dist_unit_eq_dist3 h hG O.T mem mem).2.2, inner__eq_nrm_pow2, ← FinSystemVecNe.eq53, e, nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_mul_inner_2,
    (one_one2 O h hG g).inner__eq_inner_17 hx.1, neImpImp 0 ((absEq_absEq g).ne_zero 0), neImpImp 1 ((absEq_absEq g).ne_zero 1), nrm_smul_eq_mul_nrm, mul_pow,
    nrm_pow_eq_mul_logRatio O h hG]
  ring
private theorem inner__eq_zero7 (hγ : AdmissibleWt p γ) {d : Vec p} (hd : d ≠ 0) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) :
    inner_ (O.Z.F γ d) (O.G' a) = 0 := (inner__eq_inner_ _ _).trans (((O.isFin3 h hG ha).field44 hγ).1 _ hd)
theorem nrm_eq_add_pow (hq : O.Lift ϱ γ q) (g : fn85 p j) (s) :
    nrm (fn220 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * logRatio η) + nrm (O.Z.F γ (fn300 g s)) ^ 2 :=
  nrm_pow_eq_mul_pow_mul_logRatio h hG (AtTopAndInner_.mem_closureAbs2 (atTop_singleZero_eq_gt h hG hq g s).1) (atTop_singleZero_eq_gt h hG hq g s).2
    (pred74 O h hG g hq.field44 (ne_zero44 g s)) fun _ => inner__eq_zero7 h hG hq.field44 (ne_zero44 g s)
theorem nrm_eq3 (hq : O.Lift ϱ γ q) (g : fn85 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    nrm (eqGtEq5 p C (fn220 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * logRatio η) + nrm (fn126 O γ g C s) ^ 2 := by
  obtain ⟨mem, aux46⟩ := eqGt_eq_gt_smul_add_one_mem h hG hq g C s
  exact_mod_cast nrm_pow_eq_mul_pow_mul_logRatio h hG mem aux46 (pred68 h hG hq.field44 g C s) fun i hi =>
    inner__eqGt_eq_zero (O.pred_absEq_lowEq_and_of_opposite_absEq h hG g i).1 (fun v _ => ⟨inner__eq_zero7 h hG hq.field44 (ne_zero44 g v) hi,
      (inner__eq_inner_ _ _).trans (O.pred_absEq_lowEq_and h hG hq.field44 g i (ne_zero44 g v)).2⟩) s
theorem dist_eqGt_eq_gt_smul_add_one (hq : O.Lift ϱ γ q) (g : fn85 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (eqGtEq5 p C (fn220 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • fn220 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (fn126 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (fn300 g s)) := by
  obtain ⟨mem, aux46⟩ := eqGt_eq_gt_smul_add_one_mem h hG hq g C s
  obtain ⟨mem', label⟩ := atTop_singleZero_eq_gt h hG hq g s
  rw [← (dist_unit_eq_dist3 h hG O.T mem (AtTopAndInner_.mem_closureAbs2 (mem'.smul h hG _))).1, O.T.smul_eq_smul30, ← FinSystemVecNe.eq53, ← FinSystemVecNe.eq53, aux46, label,
    smul_eq_smul _ (O.Z.F γ _), smul_smul, ← O.Z.zModNeZeroImpSmul hq.field44 _ (ne_zero44 g s)]
  exact (one_one2 O h hG g).dist_dist2 (pred68 h hG hq.field44 g C s)
    (pred74 O h hG g (hq.field44.smul _) (ne_zero44 g s)) _

end CoreLib.ModP.NSLineZeroEq
