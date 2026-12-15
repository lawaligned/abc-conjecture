module

public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
import Arithmetic.CoreLib.NSFirstZeroEq.FirstZeroEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
variable (A : GlobalSystem)

open Classical in
def symmElimSub {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive AbsNilFintype : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : AbsNilFintype ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      AbsNilFintype ι' (aux23 (symmElimSub e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      AbsNilFintype ι S a c (A.sumPrimesOfReal (symmElimSub e v) S + X)
        (y + a (e none) * (FinSystem.dimOf S - FinSystem.dimOf (aux23 (symmElimSub e v) S)) - Real.log (1 + c (e none)))

def sumMulDimOf {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * FinSystem.dimOf (U j) + Real.binEntropy (FinSystem.dimOf (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem struct_symmElim_eqSome_symmElim [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    NSFirstZeroEq.Struct42 (symmElimSub e v) (NSFirstZeroEq.eqSomeOne e) (NSFirstZeroEq.symmElimOne e v) (NSFirstZeroEq.eqNoneOne e) where
  mulEqOne := by
    ext j j'
    simp [Matrix.mul_apply, NSFirstZeroEq.eqSomeOne, symmElimSub, Matrix.one_apply]
  mulTheoremCommEq := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, NSFirstZeroEq.theoremCommRingFintype, NSFirstZeroEq.symmElimOne, symmElimSub]
  mulAddTheoremComm := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, NSFirstZeroEq.eqSomeOne, NSFirstZeroEq.theoremCommRingFintype, NSFirstZeroEq.symmElimOne, NSFirstZeroEq.eqNoneOne, symmElimSub, Matrix.one_apply]

private theorem AbsNilFintype.unfold (h : A.AbsNilFintype ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), NSFirstZeroEq.FirstZeroEq S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, NSFirstZeroEq.FirstZeroEq.fn283 S a c⟩
  | step e v S a c X y fn94 _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, NSFirstZeroEq.FirstZeroEq.add13 e (struct_symmElim_eqSome_symmElim e v) fn94 h⟩

theorem AbsNilFintype.le_add9 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.fn143) (h : A.AbsNilFintype ι (ProjLine.boxProd U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.sumMulDimOf U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.le_add9 hU

omit [Fintype ι] in
private theorem mul_eqOne_eq_submatrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * eqOneZero R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [eqOneZero, hk.symm]) (by simp)]
  simp [eqOneZero]

private theorem dimOf_aux_eq_dimOf3 (e : ι ≃ κ) (S : A.M.Sub ι) : FinSystem.dimOf (aux21 e S) = FinSystem.dimOf S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      FinSystem.dimOf (aux21 e S) ≤ FinSystem.dimOf S := fun e S => by
    rw [FinSystem.dimOf_eq_dimOf_map (eqOneZero ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : aux21 e.symm (aux21 e S) = S := by
    classical
    have one : eqOneZero ℚ e.symm * eqOneZero ℚ e = 1 := by
      rw [mul_eqOne_eq_submatrix]
      ext i j
      simp [eqOneZero, Matrix.one_apply, eq_comm]
    rw [aux21, aux21, NSFirstZeroEq.map_eq_map_mul, one, NSFirstZeroEq.map_one_matrix_eq]
  simpa only [back] using le e.symm (aux21 e S)

theorem AbsNilFintype.aux21 (h : A.AbsNilFintype ι S a c X y) (e : ι ≃ κ) :
    A.AbsNilFintype κ (aux21 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact AbsNilFintype.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y fn94 h _ =>
    have h6 : aux23 (symmElimSub (p.trans e) v) (GlobalSystem.aux21 e S) = aux23 (symmElimSub p v) S := by
      rw [aux23, GlobalSystem.aux21, NSFirstZeroEq.map_eq_map_mul, mul_eqOne_eq_submatrix]
      congr 1
      ext j k
      simp [symmElimSub]
    have h8 : A.sumPrimesOfReal (symmElimSub (p.trans e) v) (GlobalSystem.aux21 e S) = A.sumPrimesOfReal (symmElimSub p v) S :=
      tsum_congr fun ℓ => congrArg _ (relIncl_submatrix_symm_aux ℓ e (Equiv.refl ι') (symmElimSub p v) S)
    have := AbsNilFintype.step (p.trans e) v (GlobalSystem.aux21 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using fn94) (by simpa [h6] using h)
    simpa [h6, h8, dimOf_aux_eq_dimOf3] using this

theorem AbsNilFintype.shift (h : A.AbsNilFintype ι S a c X y) (α : ℝ) :
    A.AbsNilFintype ι S (fun j => a j + α) c X (y + α * FinSystem.dimOf S) := by
  induction h with
  | nil ι S a c =>
    rw [NSFirstZeroEq.eq234 S ⊥, FinSystem.dimOf_bot_sub_eq, mul_zero, add_zero]
    exact AbsNilFintype.nil ι _ _ _
  | step e v S a c X y fn94 _ ih =>
    have := AbsNilFintype.step e v S (fun j => a j + α) c X _ (by simpa using fn94) ih
    convert this using 1
    ring

private theorem log_one_add_le (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem AbsNilFintype.count2 (h : A.AbsNilFintype ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.AbsNilFintype ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, AbsNilFintype.nil ι _ _ _⟩
  | step e v S a c X y fn94 _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, AbsNilFintype.step e v S a (fun j => c j + c' j) X y' fn94 (by simpa only [add_right_comm] using h)⟩
    have := log_one_add_le (c (e none)) (c' (e none))
    rw [NSFirstZeroEq.sum_eq_none_add e]
    linarith

end GlobalSystem
end CoreLib
