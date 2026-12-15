module

public import Arithmetic.CoreLib.GlobalSystem.SubSumLog
import Arithmetic.CoreLib.GlobalSystem.ExistsFintypeImpSubUnit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
open NSActOnCast2
variable (A : GlobalSystem) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def ExistsFinImpSubUnit (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.fn143) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.AbsNilFintype (ι ⊕ μ) (aux51 S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.sumMulDimOf U a₀ ≤ y' ∧
        A.AbsNilFintype (Fin n ⊕ μ) (aux51 (ProjLine.boxProd U) S') (Sum.elim a₀ a') 0 X' y'

def ExistsFinImp5 (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.fn143) ∧
    A.AbsNilFintype (ι ⊕ Fin n) (aux51 S (ProjLine.boxProd U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.sumMulDimOf U a)

variable {A}
private theorem existsFin_iff_existsFintype {S : A.M.Sub ι} {B : ℝ} : A.ExistsFinImpSubUnit S B ↔ A.ExistsFintypeImpSubUnit S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (GeZeroAbsNil.left (b := a ∘ e.symm) e (aux_boxProd_eq_boxProd e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [sumMul_comp_eq_sumMul]; linarith, hc'⟩

private theorem existsFin4 {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.fn143) (hc : A.AbsNilFintype (ι ⊕ μ) (aux51 S (ProjLine.boxProd U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.sumMulDimOf U a) : A.ExistsFinImp5 S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := GeZeroAbsNil.right (b := a ∘ e.symm) e (aux_boxProd_eq_boxProd e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [sumMul_comp_eq_sumMul]
  linarith

theorem existsFin11 {S : A.M.Sub ι} (h : A.Struct70 S) : ∃ B, A.ExistsFinImpSubUnit S B :=
  (existsFintype4 h).imp fun _ => existsFin_iff_existsFintype.2
theorem ExistsFinImpSubUnit.le {S : A.M.Sub ι} {B : ℝ} (h : A.ExistsFinImpSubUnit S B) (n : ℕ) {s : ℝ}
    (hs : A.ExistsFinImp5 (aux10 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((existsFin_iff_existsFintype.1 h).aux10 n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem sumPrimes_ne (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Struct70 S) : A.sumPrimesOfReal t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := existsFintype4 (struct_map_sub (castMat ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.sumPrimes_eqInl_ne (sumPrimes_le_sumPrimes_eqInl t S)

variable {α s s' : ℝ}
theorem ExistsFinImp5.mono {S : A.M.Sub ι} (h : A.ExistsFinImp5 S α s) (hs : s' ≤ s) : A.ExistsFinImp5 S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem ExistsFinImp5.aux21 {S : A.M.Sub ι} (h : A.ExistsFinImp5 S α s) (e : ι ≃ κ) : A.ExistsFinImp5 (aux21 e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.aux2 (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [aux_sumCongr_aux_eq_aux, aux_refl_eq]
theorem ExistsFinImp5.mul_dimOf (S : A.M.Sub ι) (α : ℝ) : A.ExistsFinImp5 S α (α * FinSystem.dimOf S) := by
  obtain ⟨X, hc⟩ := AbsNilFintype.mul_dimOf S α
  refine existsFin4 (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.aux2 (Equiv.sumEmpty ι Empty).symm
    (aux_symm_eq aux_sumEmpty_aux_eq) fun _ => rfl) fun _ => ?_
  rw [sumMul_eq_zero, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem ExistsFinImp5.add_sumPrimes_eqInl_add {S : A.M.Sub (ι ⊕ κ)} (h' : A.ExistsFinImp5 (flat S) α s') (h : A.ExistsFinImp5 (aux50 S) α s) :
    A.ExistsFinImp5 S α (s + s' + (A.sumPrimesOfReal (eqInlOne ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, h6⟩ := hc'.add_sumPrimes_eqInl_add_le_and_absNil hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← boxProd_elim_eq_aux_boxProd, hα] at h6
  refine existsFin4 (Sum.forall.2 ⟨hU, hU'⟩) h6 fun hfin => ?_
  obtain ⟨h₁, h8⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨x2, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ h8, ENNReal.toReal_add x2 hτ] at hle
  have := hs.resolve_left h8
  have := hs'.resolve_left x2
  rw [sumMul_elim_eq_sumMul]
  linarith
theorem ExistsFinImp5.sub_sumLog {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.ExistsFinImp5 (aux23 g S) β s) :
    A.ExistsFinImp5 S α (s + (A.sumPrimesOfReal g S).toReal - sumLogOne g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.sub_sumLog (a := fun _ => α) hg hab
  have h6 := hc'.aux2 (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ aux_sumAssoc_aux_eq_aux
    (by rintro ((i | i) | i) <;> rfl)
  rw [← boxProd_eq_gt_bot_sub_unit_eq, ← boxProd_elim_eq_aux_boxProd] at h6
  refine existsFin4 (Sum.forall.2 ⟨fun _ => A.bot_mem2, hU⟩) h6 fun hfin => ?_
  obtain ⟨h8, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h8 hτ] at hle
  have := hs.resolve_left h8
  rw [sumMul_elim_eq_sumMul, sumMul_eq_gt_bot]
  linarith
theorem ExistsFinImp5.aux55 {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.fn143)
    (h : A.ExistsFinImp5 (aux51 S (ProjLine.boxProd U)) α s) : A.ExistsFinImp5 S α (s - A.sumMulDimOf U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.aux2 (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ aux_sumAssoc_aux_eq_aux
    (by rintro ((i | i) | i) <;> rfl)
  rw [← boxProd_elim_eq_aux_boxProd] at hc'
  refine existsFin4 (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [sumMul_elim_eq_sumMul]
  linarith

end GlobalSystem
end CoreLib
