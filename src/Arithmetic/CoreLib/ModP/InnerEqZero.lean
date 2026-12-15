module

public import Arithmetic.CoreLib.ModP.AverageEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity FinSystem
variable {K : Type} [Field K] {W : FieldSystem K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [ValLattice L] {x y : RFiltration L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem joint_eq_map_eq_gt_mul_one (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianRealZeroOne p q r a b) :
    RFiltration.joint x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  RFiltration.joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem inner__eq_mul (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianRealZeroOne p q r a b) : inner_ x y = p * q := by
  have field51 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := field51.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [RFiltration.inner__eq, joint_eq_map_eq_gt_mul_one h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((field51.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem step_eq_step_mul (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianRealZeroOne p q r a b) (h0 : inner_ x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← RFiltration.joint_real_ici_univ x y, joint_eq_map_eq_gt_mul_one h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← RFiltration.joint_real_univ_ici x y, joint_eq_map_eq_gt_mul_one h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, gaussianRealZeroOne]
  rcases mul_eq_zero.1 ((inner__eq_mul h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem dimOf_step_eq_dimOf {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx} (h : x.Tame I) (h' : x'.Tame I')
    (hd : Disjoint I I') (a b : ℝ) :
    dimOf ((W.F x).step a ⊓ (W.F x').step b) = dimOf ((W.F x).step a) * dimOf ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact step_eq_step_mul hn (W.inner__eq_zero6 h h' hd) a b

theorem pairwise_eq_gt_disjoint {I : Finset CoordIdx} {x : VarPath CoordIdx} (h : x.Tame I) :
    ∃ (g : ℕ → Ren) (J : ℕ → Finset CoordIdx), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).Tame (J i) := by
  choose g _ _ hg using fun c => eq_move_one c I
  refine ⟨g, fun c => I.image (CoordIdx.eqEq c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.fn175 c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (CoordIdx.eq_and_eq6 e).1.symm

theorem disjoint_range_biUnion {J : ℕ → Finset CoordIdx} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem inPolar4 {x : VarPath CoordIdx} (h : x.IsTame) : InPolar (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, tendstoAtTop, on⟩ := pairwise_eq_gt_disjoint hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.eqEq_eq_move_one (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : VarPath CoordIdx, y.Tame ((Finset.range N).biUnion J) ∧
      aux14 (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.trivObj, VarPath.trivObj_varPath_tame, W.zero_eq_zero.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, h6⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjoint_range_biUnion tendstoAtTop N)
      · rw [aux14, h6, e, W.add _ _ _ _ hy (on N) (disjoint_range_biUnion tendstoAtTop N)]
  refine inPolar9 g fun N => ?_
  obtain ⟨y, hy, h6⟩ := sum N
  rw [h6, e, W.inner__eq_zero6 hy (on N) (disjoint_range_biUnion tendstoAtTop N)]

theorem inner__eq_zero10 {I : Finset CoordIdx} {x : VarPath CoordIdx} (h : x.Tame I) {y : W.M.F} (hy : StepDefPred W I y) :
    inner_ (W.F x) y = 0 := by
  refine inner__eq_zero2 (inPolar4 ⟨I, h⟩) (supportedIn h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [inner__indic_eq_dimOf (dimOf_step_eq_dimOf h' h hd.symm b), (W.average_eq_zero_eq ⟨I, h⟩).1, mul_zero]

def indicAuxSub (U : W.M.Sub Unit) : W.M.F := (RFiltration.indic U).aux30 (-dimOf U)

theorem smul_indicAux_eq_indicAux (g : Ren) (U : W.M.Sub Unit) : g • indicAuxSub U = indicAuxSub ((W.act.hom g).app Unit U) := by
  rw [indicAuxSub, indicAuxSub, W.fintypeSubDimOf, W.smul_eq11, W.eqEq_aux_eq_eqEq_aux]
  exact congrArg (RFiltration.aux30 · _)
    (RFiltration.pushforward_indic_eq_indic _ (W.fintypeSubDimOf g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem integralDim_indicAux_eq_dimOf (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    integralDimOfTheorem (indicAuxSub U) S = dimOf (M := W.M) (S ⊓ U.pow ι) - dimOf S * dimOf U := by
  rw [indicAuxSub, integralDim_indic_aux_eq]; ring

theorem inner__indicAux_eq_inner_ (U : W.M.Sub Unit) (y : W.M.F) : inner_ (indicAuxSub U) y = inner_ (RFiltration.indic U) y - dimOf U * y.average := by
  rw [indicAuxSub, RFiltration.inner__aux_eq_inner_]; ring

theorem inner__indicAux_eq_zero {U V : W.M.Sub Unit} (h : dimOf (U ⊓ V) = dimOf U * dimOf V) : inner_ (indicAuxSub U) (indicAuxSub V) = 0 := by
  have m : totalOf (W.M.Sub Unit) = 1 := W.mass
  rw [inner__indicAux_eq_inner_, indicAuxSub, RFiltration.inner__aux_eq_inner__add_mul_average, RFiltration.inner__indic_eq, RFiltration.aux_average_eq_average, RFiltration.indic_average_eq, RFiltration.indic_average_eq, m]
  simp only [eq_dimOf, h]
  ring

theorem supportedIn_indicAux_step {I : Finset CoordIdx} {y : W.M.F} (h : SupportedIn I y) (a : ℝ) : SupportedIn I (indicAuxSub (y.step a)) :=
  fun g J hg hd => by rw [smul_indicAux_eq_indicAux, ← W.eqEq_step_eq_app, ← W.smul_eq11, h g J hg hd]

theorem inner__indicAux_step_eq {I : Finset CoordIdx} {x : VarPath CoordIdx} (h : x.Tame I) (a : ℝ) {y z : W.M.F}
    (hy : StepDefPred W I y) (hz : StepDefPred W I z) :
    inner_ (indicAuxSub ((W.F x).step a)) (y ⊞₂ z) = inner_ (indicAuxSub ((W.F x).step a)) y + inner_ (indicAuxSub ((W.F x).step a)) z := by
  have add : inner_ (W.F x) (y ⊞₂ z) = inner_ (W.F x) y + inner_ (W.F x) z := by
    rw [inner__eq_zero10 h hy, inner__eq_zero10 h hz, inner__eq_zero10 h ((zeroZero_abs_stepDef_and I).1.box y hy z hz), add_zero]
  simp only [inner__indicAux_eq_inner_, RFiltration.inner__indic_step_eq_inner__indic_step add, RFiltration.average_eq_average_add_average]
  ring

variable [W.IsDense]

theorem inPolar_indicAux_step {I : Finset CoordIdx} {x : VarPath CoordIdx} (h : x.Tame I) (a : ℝ) : InPolar (indicAuxSub ((W.F x).step a)) := by
  obtain ⟨g, J, tendstoAtTop, on⟩ := pairwise_eq_gt_disjoint h
  have e : ∀ i, g i • indicAuxSub ((W.F x).step a) = indicAuxSub ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [smul_indicAux_eq_indicAux, W.aux68 _ _ _ ⟨I, h⟩]
  refine inPolar9 g fun N => ?_
  simp only [e]
  have off : ∀ i < N, StepDefPred W (J N) (indicAuxSub ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (supportedIn_indicAux_step (supportedIn (on i)) a).offPart (tendstoAtTop hi.ne')
  have part : ∀ n ≤ N, inner_ (indicAuxSub ((W.F (x.move (g N).1)).step a))
      (aux14 (fun i => indicAuxSub ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact inner__zero_eq_zero3 _
    | succ n ih =>
      rw [aux14, inner__indicAux_step_eq (on N) a ((zeroZero_abs_stepDef_and _).1.aux14 fun i hi => off i (by omega)) (off n hn),
        ih (by omega), inner__indicAux_eq_zero (dimOf_step_eq_dimOf (on N) (on n) (tendstoAtTop (by omega)) a a), add_zero]
  rw [inner__eq_inner_, part N le_rfl]

theorem dimOf_eq_pow_eq {I : Finset CoordIdx} {U : W.M.Sub Unit} (hU : U ∈ absExistsAnd VarPath.IsTame W.F I)
    {S : W.M.Sub ι} (hS : MemExistsAbsExists W I S) : dimOf (M := W.M) (S ⊓ U.pow ι) = dimOf S * dimOf U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, LatticeSystem.Struct70 (absExistsDisjoint W I) ι T → dimOf (M := W.M) (T ⊓ U.pow ι) = dimOf T * dimOf U := by
    intro T hT
    rw [← sub_eq_zero, ← integralDim_indicAux_eq_dimOf]
    refine integralDim_eq_zero2 (inPolar_indicAux_step h a) (supportedIn_indicAux_step (supportedIn h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← integralDim_eq_inner__indic, integralDim_indicAux_eq_dimOf, LatticeSystem.Sub.pow_unit_eq2, dimOf_step_eq_dimOf h' h hd.symm, sub_self]
  have le : dimOf U ≤ 1 := (dimOf_le_dimOf2 le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, imp2⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := ModularVal.abs_sub_abs_le_spread (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := ModularVal.abs_sub_abs_le2 S T
  simp only [eq_dimOf, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |dimOf T * dimOf U - dimOf S * dimOf U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (zero_le_dimOf U)]
    nlinarith [abs_nonneg (dimOf S - dimOf T)]
  linarith [abs_sub_le (dimOf (M := W.M) (S ⊓ U.pow ι)) (dimOf T * dimOf U) (dimOf S * dimOf U)]

theorem inner__eq_zero11 {I : Finset CoordIdx} {x y : W.M.F} (hN : InPolar x) (hx : SupportedIn I x) (hy : StepDefPred W I y) :
    inner_ x y = 0 := by
  refine inner__eq_zero2 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [inner__indic_eq_dimOf fun a => ?_, average_eq_zero hN, mul_zero]
  have := dimOf_eq_pow_eq hU (hx.offPart hd.symm a)
  rwa [LatticeSystem.Sub.pow_unit_eq2, inf_comm, mul_comm] at this

end CoreLib.ModP
