module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetAbsLeSetDef
public import Arithmetic.CoreLib.JetTheory.WittVectorImpLabelledNetwork
import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
import Arithmetic.CoreLib.TopMemBot.CellInvMem
import Arithmetic.CoreLib.NSAbsOneMem.MemLp

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem
open MetricCone CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → Omega → ZMod (p ^ n)}

def absFalseEq (z : σ → ℤ) (E : σ × Bool → Omega → ZMod (p ^ n)) : σ × Bool → Omega → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def eqOneZeroDefStruct (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def absFalseEqOneTheorem (ζ : NSAbsFinEq.Struct71 W n) (j : σ → ℕ) (E : σ × Bool → Omega → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (absFalseEq z E) (eqOneZeroDefStruct n j s t)
private theorem absFalse_eq_absFalse_eqOne (z : σ → ℤ) (s t : σ → ℝ≥0) : absFalseEqOneTheorem ζ j E z s t = ζ (absFalseEq z E) (eqOneZeroDefStruct n j s t) := rfl

structure StructLtIsUniform (ζ : NSAbsFinEq.Struct71 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → Omega → ZMod (p ^ n)) where
  ex : Struct18 ζ κ
  lt : ∀ β, j β < n
  isUniform : IsUniform fun ω α => E α ω
  b : ImpFinSystemZero ζ κ j E

theorem opposite_addMul_basisVec_one {m : ℕ} {Ω : FinSystem.{0} (Fbar p)} (X : ActSysActionStruct m Ω κ) : RFiltration.Opposite (X.ζ (addMul (basisVec 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  addMul_add_one_eq (p := p) (basisVec 1) ▸ (X.field133.toMassTotalOfEq.struct_eq_gt_span 1).opposite2 1

section Plane2
variable {m : ℕ}
private theorem orAt_span_struct (v : VecPow p m) : OrAtTopDef (.span _ {v} : Struct50 p m) := .inl (Submodule.fg_span_singleton v)
private theorem orAt_one_struct (l : ℕ) : OrAtTopDef (hyp 1 l : Struct50 p m) := .inr (atTop4 1 l)
private theorem basisVec_mem_one_struct {l l' : ℕ} (ne : l ≠ l') : basisVec l ∈ (hyp 1 l' : Struct50 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem isCompl4 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {basisVec 0 + w • basisVec 1} : Struct50 p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := absEq_zero_eq_absEq (1 : fn85 p m) w
  have statement_eq : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := isCompl_span_absEq g 0
  rwa [zero, statement_eq] at this
end Plane2

namespace StructLtIsUniform
variable (d : StructLtIsUniform ζ κ j E)
def auxMapDimOf (β : σ) (z : ZMod (p ^ (j β + 1))) : Struct66 W.M := ((d.b.X β).aux38 z).map (d.b.dimOf β)
def mapDimOfStructure (β : σ) : Struct66 W.M := Struct66.map (d.b.dimOf β) ⟨_, _, opposite_addMul_basisVec_one (d.b.X β)⟩
structure Eq13 (C : MeasureFinIsFiniteMeasure (Def2 σ) (W.M.Sub Unit)) : Prop where
  cellAbsLeOneEq : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.auxMapDimOf β 0).up.step a
  cellAbsLeSubOne : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.auxMapDimOf β 0).field98.step a
  cellAbsLeEqMapDim : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.mapDimOfStructure β).up.step a
  cellAbsLeSubEq : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.mapDimOfStructure β).field98.step a
  pred5 : ∀ S, (∀ β, (d.auxMapDimOf β 0).Pred37 S ∧ (d.mapDimOfStructure β).Pred37 S) → C.Pred37 S

private abbrev Z (β : σ) (N : Struct50 p (j β)) : W.M.F := unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ N)

private theorem auxMap_eq_basisVec_zero (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.auxMapDimOf β w).up = d.Z β (.span _ {basisVec 0 + w • basisVec 1}) := by
  rw [← addMul_add_one_eq]
  exact congrArg (unitTheoremHom (d.b.dimOf β)) ((d.b.X β).aux_eq_addMul_basisVec w)
private theorem auxMap_zero_eq_basisVec (β : σ) : (d.auxMapDimOf β 0).up = d.Z β (.span _ {basisVec 0}) := by
  rw [auxMap_eq_basisVec_zero, zero_smul, add_zero]
private theorem auxMap_field_eq_one (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.auxMapDimOf β w).field98 = d.Z β (hyp 1 0) := rfl
private theorem mapDim_eq_span_basisVec (β : σ) : (d.mapDimOfStructure β).up = d.Z β (.span _ {basisVec 1}) := by
  rw [← addMul_add_one_eq]
  rfl
private theorem mapDim_field_eq_one (β : σ) : (d.mapDimOfStructure β).field98 = d.Z β (hyp 1 1) := rfl

private theorem pred80 {β : σ} {A A' N : Struct50 p (j β)} (o : RFiltration.Opposite ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : RFiltration.Pred64 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    RFiltration.Pred64 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((FinSystem.opposite10 _ _ o).eq_pred_iff _).2 ?_
  rw [FinSystem.inner__eq_inner_14, FinSystem.inner__eq_inner_14]
  exact (o.eq_pred_iff _).1 h

private theorem pred34 {β β' : σ} (ne : β ≠ β') {A A' : Struct50 p (j β)} {N : Struct50 p (j β')} (hA : OrAtTopDef A)
    (hA' : OrAtTopDef A') (hN : OrAtTopDef N) (o : RFiltration.Opposite (d.Z β A) (d.Z β A')) :
    RFiltration.Pred64 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.eq_pred_iff _).2 ?_
  rw [d.b.neImpImp β' β N A ne.symm hN hA, d.b.neImpImp β' β N A' ne.symm hN hA', add_zero]

private theorem auxMap_pred2 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : Struct50 p (j β')} (hN : OrAtTopDef N) :
    (d.auxMapDimOf β w).Pred64 (d.Z β' N) := by
  have o := (d.auxMapDimOf β w).opposite2
  rw [Struct66.Pred64, auxMap_eq_basisVec_zero, auxMap_field_eq_one] at *
  exact d.pred34 ne (orAt_span_struct _) (orAt_one_struct 0) hN o

private theorem auxMap_pred (β : σ) (w : ZMod (p ^ (j β + 1))) {N : Struct50 p (j β)} (hN : OrAtTopDef N)
    (e : N ≤ hyp 1 0 ∨ basisVec 0 + w • basisVec 1 ∈ N) : (d.auxMapDimOf β w).Pred64 (d.Z β N) := by
  have field133 := (d.b.X β).field133.toMassTotalOfEq
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (basisVec 0 + w • basisVec 1 : VecPow p (j β))
  rw [Struct66.Pred64, auxMap_eq_basisVec_zero, auxMap_field_eq_one]
  refine d.pred80 (field133.opposite2 (.inl fg) (orAt_one_struct 0) (isCompl4 w)) ?_
  rcases e with e | e
  · exact field133.pred18 fg (atTop4 1 0) (isCompl4 w) hN (.inr e)
  · exact field133.pred11 fg (atTop4 1 0) (isCompl4 w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem eq562 : RFiltration.Struct48 (fun α : σ × Bool => d.Z α.1 (.span _ {basisVec α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).field133.toMassTotalOfEq.struct_eq_gt_span 1
  have opposite2 := fun α : σ × Bool => FinSystem.opposite10 _ (d.b.dimOf α.1 Unit) ((frame α.1).opposite2 α.2.toNat)
  refine ⟨opposite2, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).pred5 b.toNat b'.toNat).imp (d.pred80 ((frame β).opposite2 _)) (d.pred80 ((frame β).opposite2 _))
  · exact ⟨d.pred34 ne (orAt_span_struct _) (orAt_one_struct _) (orAt_span_struct _) (opposite2 (β, b)),
      d.pred34 ne (orAt_span_struct _) (orAt_one_struct _) (orAt_one_struct _) (opposite2 (β, b))⟩

theorem aux489 : ∃ C, d.Eq13 C := by
  obtain ⟨C, coord, pred5⟩ := d.eq562.aux489
  let π : (σ × Bool → ℝ) → Def2 σ := fun x β => (x (β, false), x (β, true))
  have field91 : Measurable π := by fun_prop
  refine ⟨C.pullback π field91, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => pred5 S (fun ⟨β, b⟩ => ?_) _ (field91 hE)⟩
  · exact d.auxMap_zero_eq_basisVec β ▸ (coord (β, false) a).1
  · exact d.mapDim_eq_span_basisVec β ▸ (coord (β, true) a).1
  · have aux25 := hS β
    rw [Struct66.Pred37, Struct66.Pred37, auxMap_zero_eq_basisVec, mapDim_eq_span_basisVec] at aux25
    cases b
    exacts [aux25.1, aux25.2]
def C : MeasureFinIsFiniteMeasure (Def2 σ) (W.M.Sub Unit) := d.aux489.choose
theorem aux321 : d.Eq13 d.C := d.aux489.choose_spec

include d in
theorem isUniform_eq_gt_absFalse (z : σ → ℤ) : IsUniform fun ω α => absFalseEq z E α ω := by
  let eq_gt : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → eq_gt z (eq_gt z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [eq_gt, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [eq_gt]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨eq_gt z, eq_gt (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.isUniform.comp (cardDiv e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [absFalseEq, e, eq_gt]

private theorem absFalse_eq_unit_eq (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    absFalseEqOneTheorem ζ j E z s t = ζ (fun _ : Unit => absFalseEq z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [absFalse_eq_absFalse_eqOne, zeta.sub _ i _ (d.isUniform_eq_gt_absFalse z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change eqOneZeroDefStruct n j s t ((β, b), k) = _
    rw [eqOneZeroDefStruct, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [eqOneZeroDefStruct, e, ite_eq_right ne, ite_self]

theorem absFalse_single_one_zero (z : σ → ℤ) (β : σ) : absFalseEqOneTheorem ζ j E z (Pi.single β 1) 0 = (d.auxMapDimOf β (z β)).up := by
  have line := d.b.zModPowFin β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [truncMod_eq_castHom_pow_dvd_pow_zMod_pow (d.lt β), map_intCast, addMul_add_one_eq] at line
  rw [d.absFalse_eq_unit_eq z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], auxMap_eq_basisVec_zero]
  exact line.symm
theorem absFalse_zero_single_one (z : σ → ℤ) (β : σ) : absFalseEqOneTheorem ζ j E z 0 (Pi.single β 1) = (d.mapDimOfStructure β).up := by
  rw [d.absFalse_eq_unit_eq z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.finLeImp β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem absFalse_add_eq_absFalse (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    absFalseEqOneTheorem ζ j E z (s + s') (t + t') = absFalseEqOneTheorem ζ j E z s t ⊞₂ absFalseEqOneTheorem ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [absFalse_eq_absFalse_eqOne, absFalse_eq_absFalse_eqOne, absFalse_eq_absFalse_eqOne, ← zeta.add _ _ _ (d.isUniform_eq_gt_absFalse z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [eqOneZeroDefStruct, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem absFalse_smul_eq_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    absFalseEqOneTheorem ζ j E z (c • s) (c • t) = c • absFalseEqOneTheorem ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [absFalse_eq_absFalse_eqOne, absFalse_eq_absFalse_eqOne, ← zeta.smul _ _ _ (d.isUniform_eq_gt_absFalse z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [eqOneZeroDefStruct, Pi.smul_apply]
  split_ifs <;> simp

private theorem absFalse (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.auxMapDimOf β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.mapDimOfStructure β).up)) (s t : σ → ℝ≥0) : P s t (absFalseEqOneTheorem ζ j E z s t) := by
  have origin : absFalseEqOneTheorem ζ j E z 0 0 = 0 := by simpa using d.absFalse_smul_eq_smul z 0 0 0
  have sum : ∀ s t s' t', P s t (absFalseEqOneTheorem ζ j E z s t) → P s' t' (absFalseEqOneTheorem ζ j E z s' t') →
      P (s + s') (t + t') (absFalseEqOneTheorem ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.absFalse_add_eq_absFalse z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (absFalseEqOneTheorem ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.absFalse_single_one_zero z β, ← d.absFalse_smul_eq_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (absFalseEqOneTheorem ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.absFalse_zero_single_one z β, ← d.absFalse_smul_eq_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem pred58 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.auxMapDimOf β w).Pred64 (absFalseEqOneTheorem ζ j E z s t) := by
  have o := (d.auxMapDimOf β w).opposite2
  refine d.absFalse z (P := fun s _ y => s β = 0 → (d.auxMapDimOf β w).Pred64 y) (fun _ => o.pred_const 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.pred_smul6 ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.pred83 (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [MetricCone.zero_ge_zero_smul]
      exact o.pred_const 0
    · exact o.pred_smul6 (d.auxMap_eq_basisVec_zero β' _ ▸ d.auxMap_pred2 ne w (orAt_span_struct _)) c
  · rw [mapDim_eq_span_basisVec]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.auxMap_pred β w (orAt_span_struct _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVec_mem_one_struct one_ne_zero)))
    · exact d.auxMap_pred2 ne w (orAt_span_struct _)
theorem auxMap_pred_auxMap_and {β β' : σ} (h : β ≠ β') (w w') :
    (d.auxMapDimOf β w).Pred64 (d.auxMapDimOf β' w').up ∧ (d.auxMapDimOf β w).Pred64 (d.auxMapDimOf β' w').field98 :=
  ⟨d.auxMap_eq_basisVec_zero β' w' ▸ d.auxMap_pred2 h w (orAt_span_struct _), d.auxMap_pred2 h w (orAt_one_struct 0)⟩

private theorem aux133 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.fn162 (f β) = (d.auxMapDimOf β 0).up ∧ d.C.fn162 (-f β) = (d.auxMapDimOf β 0).field98) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.fn162 (g β) = (d.mapDimOfStructure β).up ∧ d.C.fn162 (-g β) = (d.mapDimOfStructure β).field98 := by
  choose f hf using fun β => NSAbsOneMem.eq_and_eq_and d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.aux321.cellAbsLeOneEq β a, d.aux321.cellAbsLeSubOne β a⟩
  choose g hg using fun β => NSAbsOneMem.eq_and_eq_and d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.aux321.cellAbsLeEqMapDim β a, d.aux321.cellAbsLeSubEq β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem cell_abs_le_add (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ add2 ω β} = (d.Z β (.span _ {basisVec 0} ⊔ .span _ {basisVec 1})).step a ∧
      d.C.cell {ω | a ≤ -add2 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.aux133
  obtain ⟨⟨x2, x3, fd⟩, eg, x4, Sec26⟩ := h β
  have field133 := (d.b.X β).field133.toMassTotalOfEq
  have field91 : Measurable fun ω : Def2 σ => add2 ω β := (measurable_pi_apply β).comp measurable_add_def_imp
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => add2 ω β := (Lp.coeFn_add _ _).trans (x2.add eg)
  have le : (.span _ {basisVec 1} : Struct50 p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (basisVec_mem_one_struct one_ne_zero)
  have le' : (.span _ {basisVec 0} : Struct50 p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (basisVec_mem_one_struct zero_ne_one)
  constructor
  · rw [← d.C.step_eq_cell_abs _ field91 e, d.C.add_eq18, x3, x4, auxMap_zero_eq_basisVec, mapDim_eq_span_basisVec, ← FinSystem.eq551,
      field133.eq224 (orAt_span_struct (basisVec 0)) (orAt_span_struct _) ((isCompl_span_absEq 1 0).disjoint.mono_right le)]
  · rw [← d.C.step_eq_cell_abs _ field91.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.add_eq18, fd, Sec26, auxMap_field_eq_one, mapDim_field_eq_one,
      ← FinSystem.eq551, field133.eq360 (orAt_one_struct 0) (orAt_one_struct 1)
        ((isCompl_span_absEq 1 0).codisjoint.symm.mono_right le')]

theorem auxMap_pred_cell_add (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.auxMapDimOf β w).Pred37 (d.C.cell (add2 ⁻¹' F)) := by
  have aux38 : ∀ β', OrAtTopDef (.span _ {basisVec 0} ⊔ .span _ {basisVec 1} : Struct50 p (j β')) := fun _ => (orAt_span_struct _).aux20 (orAt_span_struct _)
  have Pred41 : ∀ β', OrAtTopDef (hyp 1 0 ⊓ hyp 1 1 : Struct50 p (j β')) := fun _ => (orAt_one_struct 0).aux41 (orAt_one_struct 1)
  refine (d.auxMapDimOf β w).opposite2.topMem_abs_pred.cell_inv_mem d.C measurable_add_def_imp (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.cell_abs_le_add β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.auxMap_pred β w (aux38 β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.auxMap_pred2 ne w (aux38 β') a
  · rw [(d.cell_abs_le_add β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.auxMap_pred β w (Pred41 β) (.inl inf_le_left) a
    · exact d.auxMap_pred2 ne w (Pred41 β') a
theorem absFalse_zero_step_eq (s t : σ → ℝ≥0) (c : ℝ) : (absFalseEqOneTheorem ζ j E 0 s t).step c = d.C.cell {ω | c ≤ mulSum s t ω} := by
  obtain ⟨f, g, h⟩ := d.aux133
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] mulSum s t ∧ d.C.fn162 u = absFalseEqOneTheorem ζ j E 0 s t := by
    refine d.absFalse 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] mulSum s t ∧ d.C.fn162 u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [mulSum]), d.C.zero_zero2⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, x2, rfl⟩ ⟨u', x3, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (x2.add x3)).trans (.of_forall fun ω => ?_), d.C.add_eq18 u u'⟩
      simp only [mulSum, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.smul_eq_smul34, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', mulSum, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.smul_eq_smul34, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', mulSum, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, x2, hu⟩ := level
  rw [← hu, d.C.step_eq_cell_abs u (measurable_mulSum s t) x2]

include d in
private theorem absFalse_add_single_eq (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    absFalseEqOneTheorem ζ j E (z + Pi.single β c) s t = absFalseEqOneTheorem ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [absFalse_eq_absFalse_eqOne, absFalse_eq_absFalse_eqOne, ← zeta.eq_gt (absFalseEq z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.isUniform_eq_gt_absFalse z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [absFalseEq, add_mul, add_assoc]
      · simp [absFalseEq, ne]
    · simp [absFalseEq]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [eqOneZeroDefStruct, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem dependsOnRV (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : absFalseEqOneTheorem ζ j E z s t = absFalseEqOneTheorem ζ j E 0 s t := by
  have shift : ∀ z', absFalseEqOneTheorem ζ j E (z' + z) s t = absFalseEqOneTheorem ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.absFalse_add_single_eq z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, dimOf (g S) = dimOf S) ∧
    ∀ s t c, g ((absFalseEqOneTheorem ζ j E 0 s t).step c) = (absFalseEqOneTheorem ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.isUniform_eq_gt_absFalse 0).1 (d.isUniform_eq_gt_absFalse z).1 (NSImpFinSize.eqGt32 (d.isUniform_eq_gt_absFalse 0) (d.isUniform_eq_gt_absFalse z))
  have frame : (fun α => permute g (absFalseEq 0 E α)) = absFalseEq z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(eqAppUnit ⟨W.act, W.fintypeSubDimOf⟩ g).1, W.fintypeSubDimOf g Unit, fun s t c => ?_⟩
  rw [absFalse_eq_absFalse_eqOne, absFalse_eq_absFalse_eqOne, ← frame, ← zeta.field157 _ _ g (d.isUniform_eq_gt_absFalse 0)]
  rfl
end StructLtIsUniform

end CoreLib.JetTheory.TransferProp
