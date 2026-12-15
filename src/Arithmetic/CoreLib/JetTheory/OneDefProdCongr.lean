module

public import Arithmetic.CoreLib.JetTheory.DimOfAddMulBasisVec
public import Arithmetic.CoreLib.JetTheory.DefVarTDep
public import Arithmetic.CoreLib.JetTheory.AllAtoms

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem
open MetricCone CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}

private def absNoneEqGtZeroEq (n : ℕ) : Struct4 n → JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)
  | none => JetTheory.Jet.zeroEqOneJet n
  | some q => JetTheory.Jet.oneCastSuccOne q

private theorem absNone_one_eq (β : Struct4 n) : (absNoneEqGtZeroEq n β).1 = (β.eq38, β.eq40) := by cases β <;> rfl

private theorem bijective_absNone (n : ℕ) : Function.Bijective (absNoneEqGtZeroEq n) := by
  constructor
  · intro β β' h
    have h' : (β.eq38, β.eq40) = (β'.eq38, β'.eq40) := by rw [← absNone_one_eq, ← absNone_one_eq, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [JetTheory.Jet.eqOneDef] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [JetTheory.Jet.eqOneDef, hl] using hj⟩), rfl⟩

theorem one_one6 (n : ℕ) : ∃ e : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n) ≃ Struct4 n, ∀ β, (e β).eq38 = β.1.1 ∧ (e β).eq40 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijective_absNone n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijective_absNone n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, absNone_one_eq]
  exact ⟨rfl, rfl⟩
def eqv2 (n : ℕ) : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n) ≃ Struct4 n := (one_one6 n).choose
theorem eqv_eq_one2 (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) : (eqv2 n β).eq38 = β.1.1 := ((one_one6 n).choose_spec β).1
theorem eqv_eq_one (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) : (eqv2 n β).eq40 = β.1.2 := ((one_one6 n).choose_spec β).2
def oneDefProdCongr (E : bool n → Omega → ZMod (p ^ n)) : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n) × Bool → Omega → ZMod (p ^ n) :=
  fun q => E (eqv2 n q.1, q.2)
private def prodCongrReflBool (n : ℕ) : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n) × Bool ≃ bool n := (eqv2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem isUniform_eq_gt6 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → Omega → ZMod (p ^ n)} (h : IsUniform fun ω α => E α ω) : IsUniform fun ω α => E (i α) ω :=
  h.comp (cardDiv (i.symm.arrowCongr (Equiv.refl _)))
theorem isUniform_eq_gt_oneDef {E : bool n → Omega → ZMod (p ^ n)} (h : IsUniform fun ω α => E α ω) : IsUniform fun ω α => oneDefProdCongr E α ω :=
  isUniform_eq_gt6 (prodCongrReflBool n) h
theorem one_lt4 (hn : 0 < n) (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) : one11 _ β < n := by
  refine β.2.trans_le ?_
  unfold JetTheory.Jet.eqOneDef
  split_ifs
  exacts [hn, le_rfl]
theorem and_le_and2 (hn : 0 < n) (l : Fin 7) : ∃ β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold JetTheory.Jet.eqOneDef
  split_ifs
  exacts [one_pos, hn]
theorem eqOne_nonempty (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (fn216 (JetTheory.Jet.eqOneDef n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := and_le_and2 hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem o097893_eq (T : Finset (Fin 7)) : o097893 n T = (fn216 (JetTheory.Jet.eqOneDef n) T).card :=
  (Finset.card_equiv (eqv2 n) fun β => by simp [fn216, eqv_eq_one2]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [ValLattice L] (C : MeasureFinIsFiniteMeasure Ω L) {F : B → Set Ω}

private theorem cell_mem_eq_inf_eq_gt_cell (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellUnivEq
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.measurableSetImpMeasurableSet _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cell_mem_eq_sup_eq_gt_cell (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty_eq_bot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.measurableSetImpMeasurableSetImpCell _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem le_cell_abs_mem_iff_le_cell (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_mem_eq_inf_eq_gt_cell C hF]
  simp

private theorem cell_abs_exists_mem_le_iff_cell (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_mem_eq_sup_eq_gt_cell C hF]
  simp
end Finite

section Sec128
variable (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) (ω : Def2 (JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)))

private theorem single_eqv_one_struct : (Pi.single (eqv2 n β) 1 : Struct4 n → ℝ≥0) ∘ eqv2 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem mulSum_single_one_single_one_eq_add : mulSum (Pi.single β 1) (Pi.single β 1) ω = add2 ω β := by
  simp [mulSum, add2, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem mulSum_zero_single_one_eq : mulSum 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [mulSum, Pi.single_apply, apply_ite NNReal.toReal]

private theorem mulSum_zero_one_eq : mulSum 0 1 ω = ∑ β, (ω β).2 := by
  simp [mulSum]
end Sec128

variable {E : bool n → Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ κ (one11 (JetTheory.Jet.eqOneDef n)) (oneDefProdCongr E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem absEq_comp_prodCongr_eq (y : WittPt (ZMod (p ^ n))) (E : bool n → Omega → ZMod (p ^ n)) :
    absEqGt y E ∘ prodCongrReflBool n = absFalseEq (fun β => ((y β.1.1).val : ℤ)) (oneDefProdCongr E) := by
  funext ⟨β, b⟩
  cases b
  · simp [prodCongrReflBool, absEqGt, absFalseEq, oneDefProdCongr, eqv_eq_one2]
  · rfl
include d in
theorem absEq_eq_gt_one (x : StructImpGeZero (WittPt (ZMod (p ^ n))) n) : absEqStepMul ζ E σ x =
    d.geodPt.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ eqv2 n) (x.t ∘ eqv2 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have isUniform : IsUniform fun ω α => absEqGt x.y E α ω := by
    have h := isUniform_eq_gt6 (prodCongrReflBool n).symm (d.isUniform_eq_gt_absFalse fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← absEq_comp_prodCongr_eq, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (absEqGt x.y E) (prodCongrReflBool n).toEmbedding (wt x.s x.t) isUniform
    fun q hq => absurd ((prodCongrReflBool n).surjective q.1) hq
  have weights : (fun q : (JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n) × Bool) × Fin n => wt x.s x.t (prodCongrReflBool n q.1, q.2)) =
      eqOneZeroDefStruct n (one11 _) (x.s ∘ eqv2 n) (x.t ∘ eqv2 n) := by
    funext q
    simp [wt, eqOneZeroDefStruct, prodCongrReflBool, eqv_eq_one]
  rw [Equiv.coe_toEmbedding, absEq_comp_prodCongr_eq, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem absEq_zero_eq_cell_abs_mul_le (s t : Struct4 n → ℝ≥0) (c : ℝ) :
    absEqStepMul ζ E σ ⟨0, s, t, c⟩ = d.geodPt.C.cell {ω | c * σ ≤ mulSum (s ∘ eqv2 n) (t ∘ eqv2 n) ω} := by
  rw [absEq_eq_gt_one d, ← d.geodPt.zeroEqCell]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem absEq_eq_cell_abs_mul_le (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) (α : ℝ) :
    absEqStepMul ζ E σ (ZeroZero2.fn269 n (eqv2 n β) α) = d.geodPt.C.cell {ω | α * σ ≤ add2 ω β} := by
  simp only [ZeroZero2.fn269, absEq_zero_eq_cell_abs_mul_le d, single_eqv_one_struct, mulSum_single_one_single_one_eq_add]
private theorem absEq_zero_single_one_zero_eq (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) :
    absEqStepMul ζ E σ ⟨0, 0, Pi.single (eqv2 n β) 1, 0⟩ = d.geodPt.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [absEq_zero_eq_cell_abs_mul_le d, single_eqv_one_struct, Pi.zero_comp, mulSum_zero_single_one_eq, zero_mul]
private theorem measurableSet_def_abs_le_add (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) (a : ℝ) : MeasurableSet {ω : Def2 _ | a ≤ add2 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_add_def_imp)
private theorem measurableSet_def_abs_zero_le (β : JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) : MeasurableSet {ω : Def2 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : ZeroZero2} {P : Struct39} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem aux56 : (s.M n).eval (absEqStepMul ζ E σ) = d.geodPt.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_abs_mem_iff_le_cell d.geodPt.C (S := S) fun β => (measurableSet_def_abs_le_add (n := n) β P.A).inter (measurableSet_def_abs_zero_le β)
  simp only [d.geodPt.C.measurableSetImpMeasurableSet _ _ (measurableSet_def_abs_le_add _ _) (measurableSet_def_abs_zero_le _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [ZeroZero2.M, Term.le_foldrInf_eval_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    Term.eval_eq_eval, Term.atom_eval_eq, le_inf_iff, (eqv2 n).forall_congr_right.symm, absEq_eq_cell_abs_mul_le d, absEq_zero_single_one_zero_eq d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (eqv2 n).apply_symm_apply none, absEq_eq_cell_abs_mul_le d]
  exact (h _).1
include hA hN hΔ
theorem aux53 : (s.Alg n).eval (absEqStepMul ζ E σ) = d.geodPt.Alg P := by
  have h6 : MeasurableSet {ω : Def2 (JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) | ∃ β, P.A + P.Δ ≤ add2 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_def_abs_le_add β _
  have h8 : MeasurableSet {ω : Def2 (JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : absEqStepMul ζ E σ (s.zero3 n 1 1) = d.geodPt.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [ZeroZero2.zero3, absEq_zero_eq_cell_abs_mul_le d, ← mulSum_zero_one_eq, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [ZeroZero2.Alg, Term.eval_eq_eval, aux56 d hA, Struct20.Alg, Struct39.absLeInterAbs, d.geodPt.C.measurableSetImpMeasurableSet _ _ P.measurableSet_absLe_set_def2 (h6.union h8),
    d.geodPt.C.measurableSetImpMeasurableSetImpCell _ _ h6 h8]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_abs_exists_mem_le_iff_cell d.geodPt.C fun β => measurableSet_def_abs_le_add (n := n) β (P.A + P.Δ)).symm)
  simp only [Term.foldrSup_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, Term.atom_eval_eq,
    (eqv2 n).forall_congr_right.symm, absEq_eq_cell_abs_mul_le d, cut, scale]
theorem aux63 (z : WittPt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (absEqStepMul ζ E σ) =
    d.geodPt.M P ⊓ d.geodPt.Y (fun β => ((z β.1.1).val : ℤ)) (fn126 (fn216 _ T)) 0
      ((fn216 (JetTheory.Jet.eqOneDef n) T).card * P.A - θ * P.N) ⊔ d.geodPt.Alg P := by
  have weight : (fun β : Struct4 n => if β.eq38 ∈ T then (1 : ℝ≥0) else 0) ∘ eqv2 n = fn126 (fn216 _ T) := by
    funext β
    simp [fn126, fn216, eqv_eq_one2]
  have scale : (o097893 n T * s.A - θ * s.N) * σ = (fn216 (JetTheory.Jet.eqOneDef n) T).card * P.A - θ * P.N := by
    rw [o097893_eq, hA, hN]; ring
  simp only [ZeroZero2.S, Term.eval_eq_eval3, Term.eval_eq_eval, Term.atom_eval_eq, aux56 d hA, aux53 d hA hN hΔ, absEq_eq_gt_one d, ZeroZero2.imp2,
    weight, scale, Pi.zero_comp]
theorem aux57 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (absEqStepMul ζ E σ) =
    d.geodPt.M P ⊓ d.geodPt.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geodPt.Alg P := by
  have weight : (fun β : Struct4 n => ω β.eq38) ∘ eqv2 n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqv_eq_one2 β)
  simp only [ZeroZero2.S, Term.eval_eq_eval3, Term.eval_eq_eval, Term.atom_eval_eq, aux56 d hA, aux53 d hA hN hΔ, ZeroZero2.zero3, absEq_zero_eq_cell_abs_mul_le d,
    d.geodPt.zeroEqCell, weight, Pi.zero_comp, hN, mul_assoc]

end CoreLib.JetTheory.TransferProp
