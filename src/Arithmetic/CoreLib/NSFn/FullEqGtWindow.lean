module

public import Arithmetic.CoreLib.NSFn.FullTopZeroLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace NSFn5
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section Sec32
variable {X X' : Struct14 A σ} {t : X.MatrixTheoremStruct Unit} {t' : X'.MatrixTheoremStruct Unit}

def fn169 (v : ρ → ℤ) (t : X.MatrixTheoremStruct Unit) : X.MatrixTheoremStruct ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem eq_gt_unit_eq (v : ρ → ℤ) (t : X.MatrixTheoremStruct Unit) : fn169 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [fn169, Matrix.mul_apply]

omit [Fintype ρ] in
theorem ExistsMatrixGtZero.fn169 (h : ExistsMatrixGtZero a X' t' X t) (v : ρ → ℤ) : ExistsMatrixGtZero a X' (fn169 v t') X (fn169 v t) := by
  simpa only [eq_gt_unit_eq] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem GtZeroFilter.fn169 (h : GtZeroFilter σ a t) (v : ρ → ℤ) : GtZeroFilter σ a (fn169 v t) := by
  simpa only [eq_gt_unit_eq, zero_add] using (gtZero_zero_eq_gt (of fun j (_ : Unit) => (v j : ℚ))).mul (mul_eq_gt σ _) h

theorem existsMatrix_zero_top_unit_eq_top_unit (v : ρ → ℤ) (φ : ℝ) :
    ExistsMatrixGtZero 0 (Struct14.top A σ Unit) (fn169 (X := Struct14.top A σ Unit) v (zeroLeSubSmul σ Unit φ)) (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) := by
  refine ⟨_, gtZero_zero_eq_gt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨mem_top_sub_one _, ?_⟩⟩
  rw [eq_gt_unit_eq, actOn_mul_eq_actOn2, actOn_zeroLe_eq_zeroLe, actOn_zeroLe_eq_zeroLe, _root_.map_smul]

theorem existsMatrix_top_zeroLe [DecidableEq ρ] {φ : ℝ} {s : X.MatrixTheoremStruct ρ} (h : ∀ j, ExistsMatrixGtZero a (Struct14.top A σ Unit)
    (fn169 (X := Struct14.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (zeroLeSubSmul σ Unit φ)) X s) :
    ExistsMatrixGtZero a (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) X s := by
  let col (j : ρ) := fn169 (X := Struct14.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (zeroLeSubSmul σ Unit φ)
  have one : ∀ j, ExistsMatrixGtZero 0 (Struct14.top A σ ρ) (fun J => col j J * selMat ℚ fun _ : Unit => j) (Struct14.top A σ Unit) (col j) :=
    fun j => .existsMatrix_zero (fun _ _ => j) fun J x _ => ⟨mem_top_sub_one _, by rw [actOn_mul_eq_actOn2, actOn_selMat_eq_comp]⟩
  have sum := ExistsMatrixGtZero.aux16 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, fn169, zeroLeSubSmul, selMat, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end Sec32

variable {X : κ → Struct14 A σ} {X' : κ' → Struct14 A σ} {t : ∀ i, (X i).MatrixTheoremStruct Unit} {t' : ∀ i, (X' i).MatrixTheoremStruct Unit}

def eq37 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).MatrixTheoremStruct Unit) : (Struct14.fn5 X).MatrixTheoremStruct ρ := fn86 fun i => fn169 (v · i) (t i)
abbrev eqGtTopDef (ρ : Type) [Fintype ρ] (X : κ → Struct14 A σ) : Struct14 A σ := (Struct14.fn5 X).eqGtEqGt2 (Struct14.top A σ ρ)
def window (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).MatrixTheoremStruct Unit) : (eqGtTopDef ρ X).MatrixTheoremStruct ρ :=
  fun J => fromCols (eq37 v t J) (zeroLeSubSmul σ ρ φ J)

theorem mem_eqGt_one_iff_eq_gt_inl {J : ℕ} {x} :
    x ∈ ((eqGtTopDef ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (mem_top_sub_one _)).trans Struct14.mem_one_iff_eq_gt_mem_one

theorem existsMatrix_zero_eqGt_window3 (φ : ℝ) (v : Matrix ρ κ ℤ) : ExistsMatrixGtZero 0 (Struct14.fn5 X) (eq37 v t) (eqGtTopDef ρ X) (window φ v t) :=
  .eq_gt6 _ (Struct14.top A σ ρ) _ _
theorem existsMatrix_zero_top_zeroLe_eqGt_window (φ : ℝ) (v : Matrix ρ κ ℤ) : ExistsMatrixGtZero 0 (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) (eqGtTopDef ρ X) (window φ v t) :=
  .existsMatrix_zero_eqGt_eq _ (Struct14.top A σ ρ) _ _
theorem existsMatrix_zero_eqGt_window2 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    ExistsMatrixGtZero 0 (X i) (fn169 (v · i) (t i)) (eqGtTopDef ρ X) (window φ v t) :=
  (ExistsMatrixGtZero.fn120 X (fun i => fn169 (v · i) (t i)) i).trans (existsMatrix_zero_eqGt_window3 φ v)
theorem full_eqGt_window (φ : ℝ) (v : Matrix ρ κ ℤ) : Full (eqGtTopDef ρ X) (window φ v t) := (existsMatrix_zero_top_zeroLe_eqGt_window φ v).eq58 (full_top_zeroLe φ)

theorem window2 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : Struct14 A σ} {s : Y.MatrixTheoremStruct ρ}
    (h : ∀ i, ExistsMatrixGtZero a (X i) (fn169 (v · i) (t i)) Y s) (h' : ExistsMatrixGtZero a (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) Y s) :
    ExistsMatrixGtZero a (eqGtTopDef ρ X) (window φ v t) Y s :=
  (ExistsMatrixGtZero.fn5 h).eqGtEqGt2 h'

theorem existsMatrix_zero_eqGt_window {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, GtZeroFilter σ c (t i)) (hc : -c ≤ φ) :
    ExistsMatrixGtZero 0 (eqGtTopDef ρ X) (window φ v t) (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ (-c)) :=
  window2 (fun i => ((h i).fn169 _).existsMatrix_zero_top_zeroLe) ((existsMatrix_sub_top_zeroLe _ _).mono (by linarith))

theorem existsMatrix_eqGt_window_mul {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → ExistsMatrixGtZero a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    ExistsMatrixGtZero a (eqGtTopDef ρ X') (window φ' (v * q) t') (eqGtTopDef ρ X) (window φ v t) := by
  refine window2 (fun i' => ?_) (((existsMatrix_sub_top_zeroLe φ φ').mono hφ).trans (existsMatrix_zero_top_zeroLe_eqGt_window φ v))
  have term : ∀ i, ExistsMatrixGtZero a (X' i') (fun J => (q i i' : ℚ) • fn169 (v · i) (t' i') J) (eqGtTopDef ρ X) (window φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using ExistsMatrixGtZero.trivObj
    · have := (ExistsMatrixGtZero.aux453 (gtZero_zero_eq_gt2 σ (q i i')) fun _ => rfl).trans' ((h i i' hq).fn169 (v · i))
      rw [zero_add] at this
      exact this.trans (existsMatrix_zero_eqGt_window2 φ v i)
  convert ExistsMatrixGtZero.aux16 Finset.univ term using 2 with J
  ext j k
  simp [fn169, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem existsMatrix_zero_eqGt_window_fromCols_one_eqGt [DecidableEq ρ] {X : κ ⊕ ρ → Struct14 A σ} {t : ∀ i, (X i).MatrixTheoremStruct Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, ExistsMatrixGtZero 0 (X (.inr j)) (t (.inr j)) (Struct14.top A σ Unit) (zeroLeSubSmul σ Unit φ))
    (h' : ∀ j, ExistsMatrixGtZero 0 (Struct14.top A σ Unit) (zeroLeSubSmul σ Unit φ) (X (.inr j)) (t (.inr j))) :
    ExistsMatrixGtZero 0 (eqGtTopDef ρ X) (window φ' (fromCols v 1) t) (eqGtTopDef ρ fun i => X (.inl i)) (window φ v fun i => t (.inl i)) ∧
    ExistsMatrixGtZero 0 (eqGtTopDef ρ fun i => X (.inl i)) (window φ v fun i => t (.inl i)) (eqGtTopDef ρ X) (window φ' (fromCols v 1) t) := by
  refine ⟨window2 ?_ (((existsMatrix_sub_top_zeroLe φ φ').mono (by linarith)).trans (existsMatrix_zero_top_zeroLe_eqGt_window φ v)),
    window2 (fun i => existsMatrix_zero_eqGt_window2 φ' (fromCols v 1) (.inl i))
      (existsMatrix_top_zeroLe fun j => ((h' j).fn169 _).trans (existsMatrix_zero_eqGt_window2 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact existsMatrix_zero_eqGt_window2 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).fn169 _).trans (existsMatrix_zero_top_unit_eq_top_unit _ φ)).trans (existsMatrix_zero_top_zeroLe_eqGt_window φ v)

theorem gtZero_eqGt_window_mul (d : DegreeFn A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    GtZeroFilterLeAdd σ (fn269 d (eqGtTopDef ρ X) (window φ (p * v) t)) (fn269 d (eqGtTopDef ρ X) (window φ v t)) := by
  have le : ExistsMatrixGtZero 0 (eqGtTopDef ρ X) (window φ (p * v) t) (eqGtTopDef ρ X) fun J => castMat ℚ p * window φ v t J := by
    refine window2 (fun i => .trans (.aux409 fun J => ?_) ((existsMatrix_zero_eqGt_window2 φ v i).mul fun _ => castMat ℚ p))
      (.trans ⟨_, gtZero_zero_eq_gt (castMat ℚ p'), .of_forall fun J x _ => ⟨mem_top_sub_one _, ?_⟩⟩
        ((existsMatrix_zero_top_zeroLe_eqGt_window φ v).mul fun _ => castMat ℚ p))
    · ext j k
      simp [fn169, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : castMat ℚ p * castMat ℚ p' = 1 := by
        rw [castMat, castMat, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [actOn_mul_eq_actOn2, actOn_zeroLe_eq_zeroLe, actOn_zeroLe_eq_zeroLe, _root_.map_smul, actOn_eq_actOn_mul, this, actOn_one_matrix_eq2]
  have h6 : (castMat ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.gtZero14 d (full_eqGt_window φ _)).trans fun ε hε => ?_
  filter_upwards [full_eqGt_window (t := t) φ v, le_mul10 σ 0 hε] with J full tendstoAtTop
  rw [fn269, d.prodOne_mul_eq_prodOne ((eqGtTopDef ρ X).word J) full (h6 ▸ one_ne_zero), h6]
  simpa [fn269] using tendstoAtTop

theorem eqGt_window_fromBlocks_zero (d : DegreeFn A) {X : κ ⊕ κ' → Struct14 A σ} (t : ∀ i, (X i).MatrixTheoremStruct Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    fn269 d (eqGtTopDef (ρ ⊕ ρ') X) (window φ (fromBlocks v w 0 v') t) J =
      fn269 d ((eqGtTopDef ρ fun i => X (.inl i)).eqGtEqGt2 (eqGtTopDef ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (window φ v (fun i => t (.inl i)) J) (fromCols (eq37 w (fun i => t (.inr i)) J) 0) 0
          (window φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine prodOne_eq_prodOne d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (Struct14.word _ J) (fun x => ?_) ?_
  · refine mem_eqGt_one_iff_eq_gt_inl.trans (Sum.forall.trans (mem_oplus_one_iff_eq_gt_inl.trans ?_).symm)
    exact and_congr (mem_eqGt_one_iff_eq_gt_inl (X := fun i => X (.inl i))) (mem_eqGt_one_iff_eq_gt_inl (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [window, eq37, fn86, fn169, zeroLe_eq_zeroLe_sub]

end NSFn5
end CoreLib
