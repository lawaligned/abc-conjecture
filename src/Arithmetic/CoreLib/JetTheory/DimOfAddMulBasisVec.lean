module

public import Arithmetic.CoreLib.JetTheory.StructLtIsUniform
import Arithmetic.CoreLib.JetTheory.RealIciLeExp
import Arithmetic.CoreLib.JetTheory.AddMulBasisVecZero
import Arithmetic.CoreLib.JetTheory.InnerOneEqEqMin
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem
open MetricCone CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → Omega → ZMod (p ^ n)}

private theorem pred_step2 {Ω L : Type} [MeasurableSpace Ω] [ValLattice L] (C : MeasureFinIsFiniteMeasure Ω L) {x x' : RFiltration L}
    (o : RFiltration.Opposite x x') (h : ∀ F, MeasurableSet F → RFiltration.Pred37 x x' (C.cell F)) (c : ℝ) : C.Pred37 (x.step c) := by
  refine (C.pred_iff2 _).2 fun f => ((C.opposite_sub f).eq_pred_iff x).2 ?_ c
  have pred5 : ∀ g, inner_ x (C.fn162 g) + inner_ x' (C.fn162 g) = 0 := fun g => by
    rw [inner__eq_inner_ x, inner__eq_inner_ x']
    exact (o.eq_pred_iff _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [pred5 f, pred5 (-f), (C.opposite_sub f).inner__inner__le x, (C.opposite_sub f).inner__inner__le x']

namespace StructLtIsUniform
open NSAddMul
variable (d : StructLtIsUniform ζ κ j E)

private theorem unitTheorem_dimOf_addMul_basisVec_zero_eq_oneEq (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0) i)) = ζ E (oneEqAndAddOne n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [addMul_zero_eq_bot, (d.b.X β).field133.bot, oneEq_zero_eq_zero, zero_eq_zero6 h d.isUniform, unitTheoremHom, FinSystem.zero_eq_zero29]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [oneEq_add_one_eq h d.isUniform _ ⟨i, lt⟩, truncMod] using d.b.zModPowFin β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem unitTheorem_dimOf_addMul_basisVec_one_add_one (β : σ) {i : ℕ} (hi : i ≤ j β) :
    unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 1) (i + 1))) = ζ E (oneEqAndAddOne n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.finLeImp β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (oneEq_add_one_eq h d.isUniform (β, true) ⟨i, _⟩).symm

private theorem auxMap_eq_basisVec_zero (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.auxMapDimOf β z).up = unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0 + z • basisVec 1) (j β + 1))) :=
  congrArg (unitTheoremHom (d.b.dimOf β)) ((d.b.X β).aux_eq_addMul_basisVec z)

private theorem auxMap_zero_eq_basisVec (β : σ) : (d.auxMapDimOf β 0).up = unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0) (j β + 1))) := by
  rw [auxMap_eq_basisVec_zero, _root_.zero_smul, add_zero]

private def fn261 : σ × Bool → Struct66 W.M
  | (β, false) => d.auxMapDimOf β 0
  | (β, true) => d.mapDimOfStructure β

private theorem eq_oneEq_one_add : ∀ q, (d.fn261 q).up = ζ E (oneEqAndAddOne n q (j q.1 + 1))
  | (β, false) => (d.auxMap_zero_eq_basisVec β).trans (d.unitTheorem_dimOf_addMul_basisVec_zero_eq_oneEq β le_rfl)
  | (β, true) => d.unitTheorem_dimOf_addMul_basisVec_one_add_one β le_rfl

private def fn221 : MeasureFinIsFiniteMeasure (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.pullback (flat σ) (flat σ).measurable

private theorem aux463 : ∃ f : σ × Bool → Lp ℝ 2 d.fn221.ν,
    (∀ q, f q =ᵐ[d.fn221.ν] fun x => x q) ∧ ∀ q, d.fn221.fn162 (f q) = ζ E (oneEqAndAddOne n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.fn221.cell {x | a ≤ x q} = (d.fn261 q).up.step a ∧ d.fn221.cell {x | a ≤ -x q} = (d.fn261 q).field98.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.aux321.cellAbsLeOneEq β a, d.aux321.cellAbsLeSubOne β a⟩
    · exact ⟨d.aux321.cellAbsLeEqMapDim β a, d.aux321.cellAbsLeSubEq β a⟩
  choose f hf fn162 _ using RFiltration.aux463 d.fn221 cells
  exact ⟨f, hf, fun q => (fn162 q).trans (d.eq_oneEq_one_add q)⟩

include d in
private theorem pred_smul_bigSum_univ_eq_gt_smul (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    Pred14 (b • ζ E w ⊞₂ bigSum Finset.univ fun q => a q • ζ E (oneEqAndAddOne n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.isUniform, ← sum_mem_eq_bigSum h d.isUniform, ← h.add E _ _ d.isUniform]
  exact d.ex.normal E _ d.isUniform

include d in
private theorem inner__oneEq_one_add2 (q q' : σ × Bool) : inner_ (ζ E (oneEqAndAddOne n q (j q.1 + 1))) (ζ E (oneEqAndAddOne n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [inner__oneEq_eq_min h d.isUniform _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem eq_gt_gaussianReal_zero_one_add_one : d.fn221.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, fn162⟩ := d.aux463
  rw [eq_gt_gaussianReal_zero_nrm_pow_toNNReal d.fn221 hf fn162 (fun a => by simpa using d.pred_smul_bigSum_univ_eq_gt_smul 0 a 0) fun q q' ne => by simp [d.inner__oneEq_one_add2, ne]]
  simp only [← inner__eq_nrm_pow2, d.inner__oneEq_one_add2, ite_true]

theorem lawOn : d.C.ν = fn61 j κ := (flat σ).map_measurableEquiv_injective (d.eq_gt_gaussianReal_zero_one_add_one.trans (map_flat_eq_gt j κ).symm)

private theorem absFalse_single_pow_single (β : σ) : absFalseEqOneTheorem ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.auxMapDimOf β (p ^ j β)).up := by
  rw [d.absFalse_single_one_zero, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem field72 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (absFalseEqOneTheorem ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (absFalseEqOneTheorem ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (add2 ⁻¹' F) ⊔
        (absFalseEqOneTheorem ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (add2 ⁻¹' F)ᶜ := by
  rw [d.absFalse_single_pow_single]
  exact pred_step2 (d.C.pullback add2 measurable_add_def_imp) (d.auxMapDimOf β _).opposite2 (fun _ => d.auxMap_pred_cell_add β _) c F hF
def dimOfAddMulBasisVec (β : σ) : W.M.F := unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0) (j β)) ⊞₂ (d.b.X β).ζ (addMul (basisVec 1) 1))
private theorem dimOf_eq_unitTheorem_dimOf (β : σ) : d.dimOfAddMulBasisVec β = unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMulBasisVecZero p (j β))) :=
  congrArg (unitTheoremHom (d.b.dimOf β)) (addMul_basisVec_zero_addMul (d.b.X β).field133.toMassTotalOfEq)
theorem auxMap_zero_auxMap_pow (β : σ) : (d.auxMapDimOf β 0).up ⊞₂ (d.auxMapDimOf β (p ^ j β)).up = d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up := by
  rw [auxMap_zero_eq_basisVec, auxMap_eq_basisVec_zero, dimOf_eq_unitTheorem_dimOf, ← FinSystem.eq551, ← FinSystem.eq551, addMul_basisVec_zero_add (d.b.X β).field133.toMassTotalOfEq]

private theorem pred_unitTheorem_dimOf_addMul (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    RFiltration.Pred64 (unitTheoremHom (d.b.dimOf β') ((d.b.X β').ζ (addMul (basisVec l) (j β' + 1)))) (unitTheoremHom (d.b.dimOf β') ((d.b.X β').ζ (hyp 1 l)))
      (d.dimOfAddMulBasisVec β) := by
  have opposite2 : RFiltration.Opposite ((d.b.X β').ζ (addMul (basisVec l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').field133.toMassTotalOfEq.opposite2 (.inl (addMul4 _ _)) (.inr (atTop4 1 l)) (addMul_add_one_eq (basisVec l : VecPow p (j β')) ▸ isCompl_span_absEq 1 l)
  rw [dimOf_eq_unitTheorem_dimOf]
  rcases eq_or_ne β β' with rfl | ne
  · exact pred82 _ _ opposite2 (pred_addMul_basisVec_add (d.b.X β).field133.toMassTotalOfEq hl)
  · rw [(opposite10 _ _ opposite2).eq_pred_iff, d.b.neImpImp _ _ _ _ ne (.inl addMul3) (.inl (addMul4 _ _)),
      d.b.neImpImp _ _ _ _ ne (.inl addMul3) (.inr (atTop4 1 l)), add_zero]

theorem pred_dimOf_step (β : σ) (a : ℝ) : d.C.Pred37 ((d.dimOfAddMulBasisVec β).step a) :=
  d.aux321.pred5 _ fun β' => ⟨by
    rw [Struct66.Pred37, auxMap_zero_eq_basisVec]
    exact d.pred_unitTheorem_dimOf_addMul β β' (.inl rfl) a, d.pred_unitTheorem_dimOf_addMul β β' (.inr rfl) a⟩

private def oneEqFalseAddOneEqTrue (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  oneEqAndAddOne n (β, false) (j β) + oneEqAndAddOne n (β, true) 1 + oneEqAndAddOne n (β, false) (j β + 1)

private theorem dimOf_auxMap_zero_eq_oneEq (β : σ) : d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up = ζ E (oneEqFalseAddOneEqTrue n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [dimOfAddMulBasisVec, unitTheoremHom, FinSystem.eq551, oneEqFalseAddOneEqTrue, h.add E _ _ d.isUniform, h.add E _ _ d.isUniform, ← d.unitTheorem_dimOf_addMul_basisVec_zero_eq_oneEq β (j β).le_succ,
    ← d.unitTheorem_dimOf_addMul_basisVec_one_add_one β (Nat.zero_le _), ← d.unitTheorem_dimOf_addMul_basisVec_zero_eq_oneEq β le_rfl, auxMap_zero_eq_basisVec]

private theorem pred83 (β : σ) (a : ℝ) : d.fn221.Pred37 ((ζ E (oneEqFalseAddOneEqTrue n j β)).step a) := fun F hF => by
  obtain ⟨f, -, fn162⟩ := d.aux463
  rw [← d.dimOf_auxMap_zero_eq_oneEq, show (d.auxMapDimOf β 0).up = _ from d.eq_oneEq_one_add (β, false), ← fn162]
  exact (d.fn221.eq_add_and_pred (fun b G hG => d.pred_dimOf_step β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def singleFalseMul (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_singleFalse_mul_eq_false_add_mul (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, singleFalseMul j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [singleFalseMul, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem inner__oneEq_eq_false (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : inner_ (ζ E (oneEqAndAddOne n q i)) (ζ E (oneEqFalseAddOneEqTrue n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [oneEqFalseAddOneEqTrue, inner__add_eq_inner_ h d.isUniform, inner__add_eq_inner_ h d.isUniform, inner__oneEq_eq_min h d.isUniform _ _ hi (d.lt β).le,
    inner__oneEq_eq_min h d.isUniform _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), inner__oneEq_eq_min h d.isUniform _ _ hi (d.lt β)]

include d in
private theorem inner__oneEq_one_add_one_oneEq_eq (β : σ) (q : σ × Bool) :
    inner_ (ζ E (oneEqAndAddOne n q (j q.1 + 1))) (ζ E (oneEqFalseAddOneEqTrue n j β)) = singleFalseMul j β q * ((j q.1 + 1) * κ) := by
  rw [d.inner__oneEq_eq_false β q (d.lt _), singleFalseMul, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem nrm_oneEq_pow_eq_mul_add_mul (β : σ) : nrm (ζ E (oneEqFalseAddOneEqTrue n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← inner__eq_nrm_pow2]
  nth_rw 2 [oneEqFalseAddOneEqTrue]
  rw [inner__add_eq_inner_ h d.isUniform, inner__add_eq_inner_ h d.isUniform]
  simp only [inner__eq_inner_ (ζ E (oneEqFalseAddOneEqTrue n j β))]
  rw [d.inner__oneEq_eq_false β _ (d.lt β).le, d.inner__oneEq_eq_false β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.inner__oneEq_eq_false β _ (d.lt β)]
  simp
  ring

private theorem sum_singleFalse_pow_mul (β : σ) :
    ∑ q, singleFalseMul j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_singleFalse_mul_eq_false_add_mul]
  simp [singleFalseMul]
  field_simp
  ring

theorem aux28 (β : σ) (A : Set (Def2 σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    dimOf (d.C.cell A ⊓ (absFalseEqOneTheorem ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, fn162⟩ := d.aux463
  obtain ⟨μ, _, fst, h6, law⟩ := isProbabilityMeasure_and_map_eq_and d.fn221 hf fn162 (d.pred83 β) (d.pred_smul_bigSum_univ_eq_gt_smul _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have addDivMul : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.auxMapDimOf β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (oneEqFalseAddOneEqTrue n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.auxMapDimOf β 0).up.step a := by
      rw [← d.aux321.cellAbsLeOneEq]
      exact d.C.le174 hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.dimOf_auxMap_zero_eq_oneEq, ← d.auxMap_zero_auxMap_pow]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (RFiltration.step_le_step_add _ _ a a'))
  have tail := real_ici_le_exp μ (v := fun q => (j q.1 + 1) * κ) (r := singleFalseMul j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [sum_singleFalse_pow_mul]; nlinarith [addDivMul.1]) (by positivity)
    (by rw [sum_singleFalse_pow_mul]; nlinarith [addDivMul.2])
    (fun c b => by simpa only [d.inner__oneEq_one_add2, d.inner__oneEq_one_add_one_oneEq_eq, d.nrm_oneEq_pow_eq_mul_add_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [sum_singleFalse_mul_eq_false_add_mul]; exact (h _ hx).2
  rw [h6 _ _ hA', fst, show d.fn221.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.fn221.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.absFalse_single_pow_single]
  exact (ModularVal.le79 inside).trans tail
def geodPt : Struct20 p W.M j κ where
  C := d.C
  law := d.lawOn
  Y z s t := (absFalseEqOneTheorem ζ j E z s t).step
  zeroEqCell := d.absFalse_zero_step_eq
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.dependsOnRV z h)
  move := d.move
  field72 := d.field72
  meet := d.aux28
end StructLtIsUniform

end CoreLib.JetTheory.TransferProp
