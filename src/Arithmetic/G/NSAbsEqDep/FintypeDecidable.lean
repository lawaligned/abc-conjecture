import Arithmetic.G.EqGtDep
import Arithmetic.G.FintypeDecidableEqDep
import Arithmetic.CoreLib.JetTheory.DimOfAddMulBasisVec
import Arithmetic.CoreLib.JetTheory.DefVarTDep
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

open scoped NNReal
noncomputable section
namespace Arithmetic2.G
open CoreLib
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (StructLtIsUniform absFalseEq eqOneZeroDefStruct one11 mulSum add2 Def2 fn126 fn216 Struct39 Struct20 measurable_add_def_imp)

namespace NSAbsEqDep

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [ValLattice L] (C : MeasureFinIsFiniteMeasure Ω L) {F : B → Set Ω}

theorem cell_mem_eq_inf_eq_gt_cell (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellUnivEq
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert,
      C.measurableSetImpMeasurableSet _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih, Finset.inf_insert]

theorem cell_mem_eq_sup_eq_gt_cell (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty_eq_bot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert,
      C.measurableSetImpMeasurableSetImpCell _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih, Finset.sup_insert]

variable [Fintype B]

theorem le_cell_abs_mem_iff_le_cell (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_mem_eq_inf_eq_gt_cell C hF]
  simp

theorem cell_abs_exists_mem_le_iff_cell (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_mem_eq_sup_eq_gt_cell C hF]
  simp
end Finite

section Sec128
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : Def2 B)

theorem mulSum_single_one_single_one_eq_add : mulSum (Pi.single β 1) (Pi.single β 1) ω = add2 ω β := by
  simp [mulSum, add2, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem mulSum_zero_single_one_eq : mulSum 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [mulSum, Pi.single_apply, apply_ite NNReal.toReal]

theorem measurableSet_def_abs_le_add (a : ℝ) : MeasurableSet {ω : Def2 B | a ≤ add2 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_add_def_imp)

theorem measurableSet_def_abs_zero_le : MeasurableSet {ω : Def2 B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end Sec128

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem o097893_eq (T : Finset ι) : o097893 dep T = (fn216 dep T).card := by
  unfold o097893 fn216 Struct4.eq38
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem le_dep_eq_eval {L : Type} [Lattice L] (s : ZeroZero2) {V : Type} [Zero V] (f : StructImpGeZero dep V → L)
    (hB : Nonempty (Struct4 dep)) (S : L) :
    S ≤ (ZeroZero2.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (ZeroZero2.atomDepAtom dep s β).eval f := by
  have hmem : ∀ β : Struct4 dep, β ∈ (Finset.univ : Finset (Struct4 dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold ZeroZero2.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [Term.le_foldrInf_eval_iff]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem absEq_dep_eq_dep_eq (y : ι → ZMod (p ^ n)) (E : bool dep → ModP.Omega → ZMod (p ^ n)) :
    absEqGt dep y E = absFalseEq (fun β : Struct4 dep => ((y β.1.1).val : ℤ)) E := by
  funext ⟨β, b⟩
  cases b
  · change E (β, false) + y β.1.1 • E (β, true) =
      E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem dep_eq_eqOne_one (s t : Struct4 dep → ℝ≥0) : wt dep (n := n) s t = eqOneZeroDefStruct n (one11 dep) s t := rfl

variable {E : bool dep → ModP.Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ κ (one11 dep) E) (σ : ℝ)

include d in
theorem absEq_eq_gt_one (x : StructImpGeZero dep (ι → ZMod (p ^ n))) : absEqStepMul ζ E σ x =
    d.geodPt.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold absEqStepMul
  rw [absEq_dep_eq_dep_eq, dep_eq_eqOne_one]
  rfl

theorem absEq_zero_eq_cell_abs_mul_le (s t : Struct4 dep → ℝ≥0) (c : ℝ) :
    absEqStepMul ζ E σ ⟨0, s, t, c⟩ = d.geodPt.C.cell {ω | c * σ ≤ mulSum s t ω} := by
  rw [absEq_eq_gt_one d, ← d.geodPt.zeroEqCell]
  congr 1
  funext β
  simp

theorem absEq_eq_cell_abs_mul_le (β : Struct4 dep) (α : ℝ) :
    absEqStepMul ζ E σ (ZeroZero2.fn269 dep β α) = d.geodPt.C.cell {ω | α * σ ≤ add2 ω β} := by
  simp only [ZeroZero2.fn269, absEq_zero_eq_cell_abs_mul_le d, mulSum_single_one_single_one_eq_add]

theorem absEq_zero_single_one_zero_eq (β : Struct4 dep) :
    absEqStepMul ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.geodPt.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [absEq_zero_eq_cell_abs_mul_le d, mulSum_zero_single_one_eq, zero_mul]

variable {σ} {s : ZeroZero2} {P : Struct39} (hB : Nonempty (Struct4 dep)) (hA : P.A = s.A * σ)
  (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem aux56 : (ZeroZero2.M dep s (V := ι → ZMod (p ^ n))).eval (absEqStepMul ζ E σ) = d.geodPt.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_abs_mem_iff_le_cell d.geodPt.C (S := S)
    fun β => (measurableSet_def_abs_le_add (B := Struct4 dep) β P.A).inter (measurableSet_def_abs_zero_le β)
  simp only [d.geodPt.C.measurableSetImpMeasurableSet _ _ (measurableSet_def_abs_le_add _ _) (measurableSet_def_abs_zero_le _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [le_dep_eq_eval s _ hB]
  simp only [ZeroZero2.atomDepAtom, Term.eval_eq_eval, Term.atom_eval_eq, le_inf_iff, absEq_eq_cell_abs_mul_le d, absEq_zero_single_one_zero_eq d, hA]

include hB hA hN hΔ
theorem aux53 : (ZeroZero2.Alg dep s (V := ι → ZMod (p ^ n))).eval (absEqStepMul ζ E σ) = d.geodPt.Alg P := by
  have h6 : MeasurableSet {ω : Def2 (Struct4 dep) | ∃ β, P.A + P.Δ ≤ add2 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_def_abs_le_add β _
  have h8 : MeasurableSet {ω : Def2 (Struct4 dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : absEqStepMul ζ E σ (ZeroZero2.zero3 dep s 1 1) = d.geodPt.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [ZeroZero2.zero3, absEq_zero_eq_cell_abs_mul_le d, one_mul, hN]
    congr 1
    ext ω
    simp [mulSum]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [ZeroZero2.Alg, Term.eval_eq_eval, aux56 d hB hA, Struct20.Alg, Struct39.absLeInterAbs,
    d.geodPt.C.measurableSetImpMeasurableSet _ _ P.measurableSet_absLe_set_def2 (h6.union h8),
    d.geodPt.C.measurableSetImpMeasurableSetImpCell _ _ h6 h8]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right'
    (cell_abs_exists_mem_le_iff_cell d.geodPt.C fun β => measurableSet_def_abs_le_add (B := Struct4 dep) β (P.A + P.Δ)).symm)
  simp only [Term.foldrSup_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
    forall_const, Term.atom_eval_eq, absEq_eq_cell_abs_mul_le d, cut, scale]

theorem aux63 (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (ZeroZero2.S dep s (.t z T θ)).eval (absEqStepMul ζ E σ) =
      d.geodPt.M P ⊓ d.geodPt.Y (fun β => ((z β.1.1).val : ℤ)) (fn126 (fn216 dep T)) 0
        ((fn216 dep T).card * P.A - θ * P.N) ⊔ d.geodPt.Alg P := by
  have weight :
      (fun β : Struct4 dep => if Struct4.eq38 β ∈ T then (1 : ℝ≥0) else 0) = fn126 (fn216 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [fn126, fn216, Struct4.eq38, h]
  have scale : (o097893 dep T * s.A - θ * s.N) * σ = (fn216 dep T).card * P.A - θ * P.N := by
    rw [o097893_eq, hA, hN]; ring
  simp only [ZeroZero2.S, Term.eval_eq_eval3, Term.eval_eq_eval, Term.atom_eval_eq, aux56 d hB hA,
    aux53 d hB hA hN hΔ, absEq_eq_gt_one d, ZeroZero2.imp2, weight, scale]

theorem aux57 (ω : ι → ℝ≥0) (γ : ℝ) :
    (ZeroZero2.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (absEqStepMul ζ E σ) =
      d.geodPt.M P ⊓ d.geodPt.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geodPt.Alg P := by
  simp only [ZeroZero2.S, Term.eval_eq_eval3, Term.eval_eq_eval, Term.atom_eval_eq, aux56 d hB hA,
    aux53 d hB hA hN hΔ, ZeroZero2.zero3, absEq_zero_eq_cell_abs_mul_le d, d.geodPt.zeroEqCell, Struct4.eq38, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zMod_pow_modEq_zMOD {m : ℕ} (hm : m ≤ n) (y : ℤ) :
    ((y : ZMod (p ^ n)).val : ℤ) ≡ y [ZMOD (p : ℤ) ^ m] := by
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem dep2 (h6 : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    JetTheory.Jet.vanishAt dep (ModP.Fbar p)
        (JetTheory.Jet.intPt p (ModP.Fbar p) y) w θ =
      JetTheory.Jet.vanishAt dep (ModP.Fbar p)
        (JetTheory.Jet.intPt p (ModP.Fbar p)
          fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ :=
  JetTheory.Jet.vanishAt_dep_eq_vanishAt fun l _ =>
    JetTheory.Jet.truncate_intPt_eq_truncate (zMod_pow_modEq_zMOD (h6 l) _).symm

variable (p dep) {V : Type} (N : ℝ)

end Mirror

end NSAbsEqDep

theorem fintypeDecidable54 : FintypeDecidableEqDep :=
  ⟨fun d => NSAbsEqDep.aux56 d, fun d => NSAbsEqDep.aux53 d, fun d => NSAbsEqDep.aux63 d,
    fun d => NSAbsEqDep.aux57 d, NSAbsEqDep.dep2⟩

end Arithmetic2.G
