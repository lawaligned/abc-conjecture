import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.DimOfAddMulBasisVec
import Arithmetic.CoreLib.JetTheory.RealIciLeExp
import Arithmetic.CoreLib.JetTheory.AddMulBasisVecZero
import Arithmetic.CoreLib.JetTheory.InnerOneEqEqMin
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem CoreLib.MetricCone CoreLib.ModP CoreLib.JetTheory
open CoreLib.JetTheory.TransferProp
open CoreLib.JetTheory.TransferProp.NSAddMul

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → Omega → ZMod (p ^ n)}

section Sec75
variable (d : StructLtIsUniform ζ κ j E)

private theorem unitTheorem_dimOf_addMul_basisVec2 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0) i)) = ζ E (oneEqAndAddOne n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [addMul_zero_eq_bot, (d.b.X β).field133.bot, oneEq_zero_eq_zero, zero_eq_zero6 h d.isUniform, unitTheoremHom, FinSystem.zero_eq_zero29]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [oneEq_add_one_eq h d.isUniform _ ⟨i, lt⟩, truncMod] using
      d.b.zModPowFin β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem unitTheorem_dimOf_addMul_basisVec (β : σ) {i : ℕ} (hi : i ≤ j β) :
    unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 1) (i + 1))) = ζ E (oneEqAndAddOne n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.finLeImp β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (oneEq_add_one_eq h d.isUniform (β, true) ⟨i, _⟩).symm

private theorem auxMap_eq_unitTheorem_dimOf (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.auxMapDimOf β z).up = unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0 + z • basisVec 1) (j β + 1))) :=
  congrArg (unitTheoremHom (d.b.dimOf β)) ((d.b.X β).aux_eq_addMul_basisVec z)

private theorem auxMap_zero_eq_unitTheorem (β : σ) :
    (d.auxMapDimOf β 0).up = unitTheoremHom (d.b.dimOf β) ((d.b.X β).ζ (addMul (basisVec 0) (j β + 1))) := by
  rw [auxMap_eq_unitTheorem_dimOf, _root_.zero_smul, add_zero]

private def absFalseEqGtZero : σ × Bool → CoreLib.JetTheory.Struct66 W.M
  | (β, false) => d.auxMapDimOf β 0
  | (β, true) => d.mapDimOfStructure β

private theorem absFalse_eq_oneEq_one : ∀ q, (absFalseEqGtZero d q).up = ζ E (oneEqAndAddOne n q (j q.1 + 1))
  | (β, false) => (auxMap_zero_eq_unitTheorem d β).trans (unitTheorem_dimOf_addMul_basisVec2 d β le_rfl)
  | (β, true) => unitTheorem_dimOf_addMul_basisVec d β le_rfl

private def pullbackFlatMeasurable : MeasureFinIsFiniteMeasure (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.pullback (flat σ) (flat σ).measurable

private theorem pullbackFlat_eq_pullbackFlat_eq : ∃ f : σ × Bool → Lp ℝ 2 (pullbackFlatMeasurable d).ν,
    (∀ q, f q =ᵐ[(pullbackFlatMeasurable d).ν] fun x => x q) ∧
      ∀ q, (pullbackFlatMeasurable d).fn162 (f q) = ζ E (oneEqAndAddOne n q (j q.1 + 1)) := by
  have cells : ∀ q a, (pullbackFlatMeasurable d).cell {x | a ≤ x q} = (absFalseEqGtZero d q).up.step a ∧
      (pullbackFlatMeasurable d).cell {x | a ≤ -x q} = (absFalseEqGtZero d q).field98.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.aux321.cellAbsLeOneEq β a, d.aux321.cellAbsLeSubOne β a⟩
    · exact ⟨d.aux321.cellAbsLeEqMapDim β a, d.aux321.cellAbsLeSubEq β a⟩
  choose f hf fn162 _ using RFiltration.aux463 (pullbackFlatMeasurable d) cells
  exact ⟨f, hf, fun q => (fn162 q).trans (absFalse_eq_oneEq_one d q)⟩

include d in
private theorem pred_smul_bigSum_univ (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    Pred14 (b • ζ E w ⊞₂ bigSum Finset.univ fun q => a q • ζ E (oneEqAndAddOne n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.isUniform, ← sum_mem_eq_bigSum h d.isUniform, ← h.add E _ _ d.isUniform]
  exact d.ex.normal E _ d.isUniform

include d in
private theorem inner__oneEq_one_add_one_oneEq_one (q q' : σ × Bool) :
    inner_ (ζ E (oneEqAndAddOne n q (j q.1 + 1))) (ζ E (oneEqAndAddOne n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [inner__oneEq_eq_min h d.isUniform _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def oneEqFalseAdd (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  oneEqAndAddOne n (β, false) (j β) + oneEqAndAddOne n (β, true) 1 + oneEqAndAddOne n (β, false) (j β + 1)

private theorem dimOf_auxMap_zero_eq_oneEq (β : σ) : d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up = ζ E (oneEqFalseAdd n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [StructLtIsUniform.dimOfAddMulBasisVec, unitTheoremHom, FinSystem.eq551, oneEqFalseAdd, h.add E _ _ d.isUniform, h.add E _ _ d.isUniform,
    ← unitTheorem_dimOf_addMul_basisVec2 d β (j β).le_succ, ← unitTheorem_dimOf_addMul_basisVec d β (Nat.zero_le _),
    ← unitTheorem_dimOf_addMul_basisVec2 d β le_rfl, auxMap_zero_eq_unitTheorem]

private theorem pred83 (β : σ) (a : ℝ) :
    (pullbackFlatMeasurable d).Pred37 ((ζ E (oneEqFalseAdd n j β)).step a) := fun F hF => by
  obtain ⟨f, -, fn162⟩ := pullbackFlat_eq_pullbackFlat_eq d
  rw [← dimOf_auxMap_zero_eq_oneEq d, show (d.auxMapDimOf β 0).up = _ from absFalse_eq_oneEq_one d (β, false), ← fn162]
  exact ((pullbackFlatMeasurable d).eq_add_and_pred (fun b G hG => d.pred_dimOf_step β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def singleFalseMulAddOne (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_singleFalse_mul_eq (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, singleFalseMulAddOne j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [singleFalseMulAddOne, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem inner__oneEq_eq_false_min_mul_zero (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    inner_ (ζ E (oneEqAndAddOne n q i)) (ζ E (oneEqFalseAdd n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [oneEqFalseAdd, inner__add_eq_inner_ h d.isUniform, inner__add_eq_inner_ h d.isUniform, inner__oneEq_eq_min h d.isUniform _ _ hi (d.lt β).le,
    inner__oneEq_eq_min h d.isUniform _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), inner__oneEq_eq_min h d.isUniform _ _ hi (d.lt β)]

include d in
private theorem inner__oneEq_one_add (β : σ) (q : σ × Bool) :
    inner_ (ζ E (oneEqAndAddOne n q (j q.1 + 1))) (ζ E (oneEqFalseAdd n j β)) =
      singleFalseMulAddOne j β q * ((j q.1 + 1) * κ) := by
  rw [inner__oneEq_eq_false_min_mul_zero d β q (d.lt _), singleFalseMulAddOne, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem nrm_oneEq_pow_eq (β : σ) : nrm (ζ E (oneEqFalseAdd n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← inner__eq_nrm_pow2]
  nth_rw 2 [oneEqFalseAdd]
  rw [inner__add_eq_inner_ h d.isUniform, inner__add_eq_inner_ h d.isUniform]
  simp only [inner__eq_inner_ (ζ E (oneEqFalseAdd n j β))]
  rw [inner__oneEq_eq_false_min_mul_zero d β _ (d.lt β).le, inner__oneEq_eq_false_min_mul_zero d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    inner__oneEq_eq_false_min_mul_zero d β _ (d.lt β)]
  simp
  ring

private theorem sum_singleFalse_pow_mul_one_add_one (β : σ) :
    ∑ q, singleFalseMulAddOne j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_singleFalse_mul_eq]
  simp [singleFalseMulAddOne]
  field_simp
  ring

private theorem pred_dimOf_auxMap_zero (β : σ) (c : ℝ) :
    d.C.Pred37 ((d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up).step c) := fun F hF => by
  have h := pred83 d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← dimOf_auxMap_zero_eq_oneEq d] at h

private theorem cell_abs_le_one (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (absFalseEqOneTheorem ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up).step (c + c') := by
  rw [d.absFalse_single_one_zero, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.aux321.cellAbsLeOneEq, ← d.auxMap_zero_auxMap_pow]
  exact RFiltration.step_le_step_add _ _ c c'

private theorem mul_le2 (β : σ) (A : Set (Def2 σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    dimOf (d.C.cell A ⊓ (d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, fn162⟩ := pullbackFlat_eq_pullbackFlat_eq d
  obtain ⟨μ, _, fst, h6, law⟩ :=
    isProbabilityMeasure_and_map_eq_and (pullbackFlatMeasurable d) hf fn162 (pred83 d β) (pred_smul_bigSum_univ d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have addDivMul : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := real_ici_le_exp μ (v := fun q => (j q.1 + 1) * κ) (r := singleFalseMulAddOne j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [sum_singleFalse_pow_mul_one_add_one]; nlinarith [addDivMul.1]) (by positivity)
    (by rw [sum_singleFalse_pow_mul_one_add_one]; nlinarith [addDivMul.2])
    (fun c b => by simpa only [inner__oneEq_one_add_one_oneEq_one d, inner__oneEq_one_add d, nrm_oneEq_pow_eq d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [sum_singleFalse_mul_eq]; exact h _ hx
  rw [h6 _ _ hA', fst, show (pullbackFlatMeasurable d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (pullbackFlatMeasurable d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [dimOf_auxMap_zero_eq_oneEq d]
  exact tail

end Sec75

theorem factPrime97 : FactPrimeNeZero21 := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.geodPt with
    Ξ := fun β c => (d.dimOfAddMulBasisVec β ⊞₂ (d.auxMapDimOf β 0).up).step c
    pred5 := pred_dimOf_auxMap_zero d
    inf_le := cell_abs_le_one d
    tail := fun β A c s hA hs h => mul_le2 d β A c s hA hs h }, rfl⟩

end Arithmetic2.Assembly
