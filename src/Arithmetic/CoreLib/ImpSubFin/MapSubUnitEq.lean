module

public import Arithmetic.CoreLib.DegreeFn.StructBoxProd
public import Arithmetic.CoreLib.ImpMonotoneLe.Nonempty
public import Arithmetic.CoreLib.NSFn.UltrafilterFilterLe
import Arithmetic.CoreLib.NSFn.FullEqGtWindow

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem zero_lt_zeroLe2 (u ϑ : ℝ) : 0 < zeroLeExp u ϑ := NSFn5.zero_lt_zeroLe u ϑ
theorem abs_log_zeroLe_sub_mul_abs_le {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (zeroLeExp u ϑ) - ϑ * u| ≤ Real.log 2 :=
  NSFn5.abs_log_zeroLe_sub hu ϑ

structure ImpSubFin (A : GlobalSystem) (σ : UltrafilterFilterLe) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.Struct70 (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (t J) (Real.exp (c * σ.u J))

namespace ImpSubFin
open GlobalSystem NSFn5
variable {A : GlobalSystem} {σ : UltrafilterFilterLe}

def Le (l' l : ImpSubFin A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ LatticeSystem.Sub.pullback (l'.t J - l.t J * g J) ⊥

private theorem field125 (l : ImpSubFin A σ) : NSFn5.Mul2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, NSFn5.Mul2] using l.rank
private abbrev fn287 (l : ImpSubFin A σ) : Struct14 A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.field125⟩
private theorem iff_existsMatrix_zero {l' l : ImpSubFin A σ} : Le l' l ↔ ExistsMatrixGtZero 0 l'.fn287 l'.t l.fn287 l.t := by
  refine exists_congr fun g => and_congr (by simp only [GtZeroFilter, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [LatticeSystem.Sub.map_le_iff_le_pullback]
  simp only [LatticeSystem.Sub.mem_one_of_le_iff, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_mul_eq_actOn2, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem gtZero11 (l : ImpSubFin A σ) : ∃ c, GtZeroFilter σ c l.t := l.norm.imp fun _ => gtZero6

theorem Le.aux37 (l : ImpSubFin A σ) : Le l l := iff_existsMatrix_zero.2 (.aux37 _ _)
theorem Le.trans {l₁ l₂ l₃ : ImpSubFin A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  iff_existsMatrix_zero.2 ((iff_existsMatrix_zero.1 h).trans (iff_existsMatrix_zero.1 h'))
instance : Preorder (ImpSubFin A σ) where
  le := Le
  le_refl := Le.aux37
  le_trans _ _ _ := Le.trans

theorem absLe_submatrix_equivFin_symm {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      AbsLeDef ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ tendstoAtTop k _ => tendstoAtTop k _
def ofData {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.Struct70 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (t J) (Real.exp (c * σ.u J))) : ImpSubFin A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => aux21 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => struct_map_sub _ (word J), rank, absLe_submatrix_equivFin_symm norm⟩

theorem aux260 (σ : UltrafilterFilterLe) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := mul_eq_gt σ _
theorem absLe_one_matrix_unit (σ : UltrafilterFilterLe) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    AbsLeDef (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def aux36 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Struct70 (S J)) : ImpSubFin A σ :=
  ofData (ι := fun _ => Unit) S (fun _ => 1) h (aux260 σ) (absLe_one_matrix_unit σ)
def o : ImpSubFin A σ := aux36 (fun _ => ⊤) fun _ => struct_top_sub

theorem absLe_zeroLe_smul_exp (ϑ : ℝ) (l : ImpSubFin A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    AbsLeDef (zeroLeExp (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.gtZero11
  ⟨_, h.smul (gtZero_eq_gt_zeroLe σ ϑ) 1 one_pos⟩
def fn210 (ϑ : ℝ) (l : ImpSubFin A σ) : ImpSubFin A σ :=
  ⟨l.m, l.S, fun J => zeroLeExp (σ.u J) ϑ • l.t J, l.word, l.rank, absLe_zeroLe_smul_exp ϑ l⟩
def eqEq9 (g : ℕ → RenamingGroup CoordIdx) (l : ImpSubFin A σ) : ImpSubFin A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => struct_app _ (l.word J), l.rank, l.norm⟩
def ExistsSubLe (l : ImpSubFin A σ) : Prop := ∃ φ, fn210 (-φ) o ≤ l

private theorem existsMatrix_zero_sub_impSub (φ : ℝ) :
    ExistsMatrixGtZero 0 (fn210 (-φ) (o : ImpSubFin A σ)).fn287 (fn210 (-φ) o).t (Struct14.top A σ Unit) (zeroLeSubSmul σ Unit φ) :=
  .existsMatrix_zero (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨LatticeSystem.Sub.mem_top_sub_one _, by
    rw [actOn_zeroLe_eq_zeroLe]
    exact (smul_eq_smul40 _ _ x).trans (congrArg _ ((actOn_submatrix_eq_actOn _ _ _ x).trans (actOn_one_matrix_eq2 _)))⟩
private theorem existsMatrix_zero_top_unit (φ : ℝ) :
    ExistsMatrixGtZero 0 (Struct14.top A σ Unit) (zeroLeSubSmul σ Unit φ) (fn210 (-φ) (o : ImpSubFin A σ)).fn287 (fn210 (-φ) o).t :=
  .existsMatrix_zero (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, LatticeSystem.Sub.mem_top_sub_one _, actOn_eq_gt (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [actOn_zeroLe_eq_zeroLe]
      refine ((smul_eq_smul40 _ _ _).trans (congrArg _ ((actOn_submatrix_eq_actOn _ _ _ _).trans ?_))).symm
      exact actOn_one_matrix_eq2 (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def iInf2 (ρ : Type) [Fintype ρ] (l : κ → ImpSubFin A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  aux51 (⨅ i, ((l i).S J).pullback fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def fromColsEqGt (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (zeroLeExp (σ.u J) (-φ) • 1)
variable (d : DegreeFn A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) : ℝ :=
  Fintype.card ρ * φ + fn139 σ.𝒰 fun J => d.prodOneSubDimOf (iInf2 ρ l J) (fromColsEqGt φ v l J) / σ.u J
theorem struct_iInf2 (l : κ → ImpSubFin A σ) (J : ℕ) : A.Struct70 (iInf2 ρ l J) :=
  struct_aux2 (struct_iInf fun i => struct_pullback_sub _ ((l i).word J)) struct_top_sub

private abbrev eqGtWindow (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) : ℕ → ℝ :=
  fn269 d (eqGtTopDef ρ fun i => (l i).fn287) (window φ v fun i => (l i).t)
private theorem prodOne_iInf_fromCols_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) (J : ℕ) :
    d.prodOneSubDimOf (iInf2 ρ l J) (fromColsEqGt φ v l J) = eqGtWindow d φ v l J := by
  have : iInf2 ρ l J = (eqGtTopDef ρ fun i => (l i).fn287).S J := by
    refine congrArg (aux51 · ⊤) (iInf_congr fun i => congrArg (LatticeSystem.Sub.pullback · _) ?_)
    ext a p
    simp [selMat]
  rw [this]
  rfl
private theorem tendsto_eq_gt_eqGt_div_sub_card (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) :
    Tendsto (fun J => eqGtWindow d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).gtZero11
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, prodOne_iInf_fromCols_eq]
  exact tendsto_eq_gt_div13 d (existsMatrix_zero_top_zeroLe_eqGt_window φ v) (existsMatrix_zero_eqGt_window (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem le_add_card_mul_sub_add {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → ImpSubFin A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → ImpSubFin A σ} (h : ExistsMatrixGtZero a (eqGtTopDef ρ fun i => (l' i).fn287) (window φ' v' fun i => (l' i).t)
      (eqGtTopDef ρ fun i => (l i).fn287) (window φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.aux142 d (full_eqGt_window φ' v') (tendsto_eq_gt_eqGt_div_sub_card d φ' v' l') (tendsto_eq_gt_eqGt_div_sub_card d φ v l)]

theorem tendsto_eq_gt_prodOne_iInf_fromCols_div (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) :
    Tendsto (fun J => d.prodOneSubDimOf (iInf2 ρ l J) (fromColsEqGt φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [prodOne_iInf_fromCols_eq] using tendsto_eq_gt_eqGt_div_sub_card d φ v l
theorem eq_gt_eqEq_eq (g : ℕ → RenamingGroup CoordIdx) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) :
    r d φ v (fun i => eqEq9 g (l i)) = r d φ v l := by
  have sub : ∀ J, iInf2 ρ (fun i => eqEq9 g (l i)) J = (A.act.hom (g J)).app _ (iInf2 ρ l J) := fun J => by
    rw [iInf2, iInf2, LatticeSystem.Hom.app_oplus_eq_app_oplus_app, LatticeSystem.Hom.app_top_eq_top, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (aux51 · ⊤) (((A.act.hom (g J)).app_inf_eq_inf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).fintypeMatrix3 _ _
  refine congrArg (_ + fn139 σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.prodOne_app_eq_prodOne (g J) (struct_iInf2 l J) _
end Family

theorem tendsto_eq_gt_mulLog_div_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * mulLogMul (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendsto_eq_gt_div6 (f := fun _ => 0) (fun ε hε => ?_) (Mul2.gtZero_eq_gt_mul h) (by simp)
  filter_upwards [le_mul10 σ 0 hε] with J tendstoAtTop using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_mulLog _)) tendstoAtTop

private theorem existsMatrix (ϑ : ℝ) (l : ImpSubFin A σ) : ExistsMatrixGtZero ϑ (fn210 ϑ l).fn287 (fn210 ϑ l).t l.fn287 l.t :=
  .aux453 (X := l.fn287) (gtZero_eq_gt_zeroLe σ ϑ) fun _ => rfl
private theorem existsMatrix_sub (ϑ : ℝ) (l : ImpSubFin A σ) : ExistsMatrixGtZero (-ϑ) l.fn287 l.t (fn210 ϑ l).fn287 (fn210 ϑ l).t :=
  .aux453 (X := l.fn287) (gtZero_sub_eq_gt σ ϑ) fun _ => (inv_smul_smul₀ (zero_lt_zeroLe2 _ _).ne' _).symm

variable (d : DegreeFn A)
theorem monotone2 (ϑ : ℝ) : Monotone (fn210 ϑ : ImpSubFin A σ → ImpSubFin A σ) :=
  fun _ _ h => iff_existsMatrix_zero.2 ((iff_existsMatrix_zero.1 h).smul _)
theorem add_add (ϑ h6 : ℝ) (l : ImpSubFin A σ) : fn210 h6 (fn210 ϑ l) ≤ fn210 (ϑ + h6) l ∧ fn210 (ϑ + h6) l ≤ fn210 h6 (fn210 ϑ l) :=
  ⟨iff_existsMatrix_zero.2 ((((existsMatrix h6 _).trans' (existsMatrix ϑ l)).trans' (existsMatrix_sub (ϑ + h6) l)).mono (by linarith)),
    iff_existsMatrix_zero.2 ((((existsMatrix (ϑ + h6) l).trans' (existsMatrix_sub ϑ l)).trans' (existsMatrix_sub h6 _)).mono (by linarith))⟩
theorem zero8 (l : ImpSubFin A σ) : fn210 0 l ≤ l := iff_existsMatrix_zero.2 (existsMatrix 0 l)
theorem leLe (ϑ : ℝ) (h : 0 ≤ ϑ) (l : ImpSubFin A σ) : l ≤ fn210 ϑ l := iff_existsMatrix_zero.2 ((existsMatrix_sub ϑ l).mono (neg_nonpos.2 h))

private theorem eq_zero104 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → ImpSubFin A σ}
    (h : ∀ i, GtZeroFilter σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendsto_eq_gt_eqGt_div_sub_card d φ v l
  have h₁ := (existsMatrix_zero_top_zeroLe_eqGt_window φ v).aux142 d (full_top_zeroLe φ) (tendsto_eq_gt_top d φ) lim
  have h₂ := (existsMatrix_zero_eqGt_window (X := fun i => (l i).fn287) v h (neg_neg φ).le).aux142 d (full_eqGt_window φ v) lim
    (tendsto_eq_gt_top d _)
  linarith
theorem eq_zero2 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) :
    r d φ v l = 0 := eq_zero104 d v isEmptyElim
theorem aux64 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → ImpSubFin A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => fn210 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := existsMatrix_zero_eqGt_window_fromCols_one_eqGt (X := fun i => (Sum.elim l (fun _ => fn210 (-φ) o) i).fn287)
    (t := fun i => (Sum.elim l (fun _ => fn210 (-φ) o) i).t) h v (fun _ => existsMatrix_zero_sub_impSub φ) fun _ => existsMatrix_zero_top_unit φ
  linarith [le_add_card_mul_sub_add d (l := l) h₁, le_add_card_mul_sub_add d (l' := l) h₂]
theorem aux58 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ) :
    r d (φ - ϑ) v (fun i => fn210 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := le_add_card_mul_sub_add d (l := l) (l' := fun i => fn210 ϑ (l i)) (existsMatrix_eqGt_window_mul (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact existsMatrix ϑ (l i)) (by linarith))
  have h₂ := le_add_card_mul_sub_add d (l := fun i => fn210 ϑ (l i)) (l' := l) (existsMatrix_eqGt_window_mul (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact existsMatrix_sub ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem aux62 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → ImpSubFin A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ImpSubFin A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, eqGtWindow d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = eqGtWindow d φ v l J + eqGtWindow d φ v' l' J := by
    intro J
    refine (eqGt_window_fromBlocks_zero d _ φ v 0 v' J).trans (.trans (congrArg (d.prodOneSubDimOf _) ?_)
      (d.prodOne_aux_fromBlocks_zero (Struct14.word _ J) (Struct14.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendsto_eq_gt_eqGt_div_sub_card d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendsto_eq_gt_eqGt_div_sub_card d φ v l).add (tendsto_eq_gt_eqGt_div_sub_card d φ v' l'))]
theorem aux60 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → ImpSubFin A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → ImpSubFin A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using le_add_card_mul_sub_add d (existsMatrix_eqGt_window_mul (φ := φ) (φ' := φ) v q (fun i i' hq => iff_existsMatrix_zero.1 (h i i' hq)) (sub_self φ).le)
theorem aux61 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → ImpSubFin A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ImpSubFin A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have fn103 : GtZeroFilterLeAdd σ (fun J => eqGtWindow d φ v l J + eqGtWindow d φ v' l' J)
      (eqGtWindow d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [eqGtWindow, eqGtWindow, eqGtWindow, funext (eqGt_window_fromBlocks_zero d _ φ v w v')]
    exact gtZero_eq_gt_add_eqGt_eq_gt d _ (full_eqGt_window φ v) (full_eqGt_window φ v')
  have := fn103.aux142 (by simpa only [add_div] using (tendsto_eq_gt_eqGt_div_sub_card d φ v l).add (tendsto_eq_gt_eqGt_div_sub_card d φ v' l'))
    (tendsto_eq_gt_eqGt_div_sub_card d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem aux59 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → ImpSubFin A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → ImpSubFin A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := aux61 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := aux60 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (gtZero_eqGt_window_mul d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).aux142
    (tendsto_eq_gt_eqGt_div_sub_card d φ _ l) (tendsto_eq_gt_eqGt_div_sub_card d φ _ l)
  have h₄ := aux60 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := aux62 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [eq_zero2 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem tendsto_eq_gt_unit_eq_gt (l : ImpSubFin A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.gtZero11
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (eq_zero104 d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def eqGtEq6 (σ : UltrafilterFilterLe) : ImpMonotoneLe (ImpSubFin A σ) where
  o := o
  sh := fn210
  monotone2 := monotone2
  add_add := add_add
  zero8 := zero8
  leLe := leLe
  r φ := fun v l => r d φ v l
  eq_zero2 := eq_zero2 d
  aux64 := aux64 d
  aux58 := aux58 d
  aux62 := aux62 d
  aux60 := aux60 d
  aux59 := aux59 d
  aux61 := aux61 d
  tendsto_eq_gt_unit_eq_gt := tendsto_eq_gt_unit_eq_gt d

variable {d} (R : (eqGtEq6 d σ).Real)
theorem app_eq7 : ∃ a : R.C.SysAction (ℕ → RenamingGroup CoordIdx), ∀ g l, a.app g (R.U l) = R.U (eqEq9 g l) := by
  refine R.app_eq7 eqEq9 (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => eq_gt_eqEq_eq d g φ
  · simp only [eqEq9, Pi.one_apply, A.act.one]
  · simp only [eqEq9, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [eqGtEq6, eqEq9, o, aux36, ofData]
    congr
    exact funext fun J => ((A.act.hom (g J)).fintypeMatrix2 _ _).trans (congrArg _ (A.act.hom (g J)).app_top_eq_top)
private theorem ExistsSubLe.sub_le_and_existsMatrix {l : ImpSubFin A σ} (h : l.ExistsSubLe) :
    ∃ φ, fn210 (-φ) o ≤ l ∧ ExistsMatrixGtZero 0 (Struct14.top A σ Unit) (zeroLeSubSmul σ Unit φ) l.fn287 l.t :=
  h.imp fun φ hφ => ⟨hφ, (existsMatrix_zero_top_unit φ).trans (iff_existsMatrix_zero.1 hφ)⟩
theorem ExistsSubLe.map_sub_unit_eq {l : ImpSubFin A σ} (h : l.ExistsSubLe) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.sub_le_and_existsMatrix
  hφ.eq58 (full_top_zeroLe φ)
theorem ExistsSubLe.U {l : ImpSubFin A σ} (h : l.ExistsSubLe) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.powerOf φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.powerOf (-φ) R.C.o) ∧
    Tendsto (fun J => d.prodOneSubDimOf (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toSubUnitFintype.fn269 (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.sub_le_and_existsMatrix
  obtain ⟨c, hc⟩ := l.gtZero11
  have h6 : R.C.o ∈ R.C.C Unit := R.eq72 ▸ R.mem _
  have h8 : ∀ ψ, R.U (fn210 (-ψ) o) = R.C.powerOf ψ R.C.o := fun ψ => by
    rw [← R.eq72]
    exact (R.eqPowerOfSub (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.powerOf φ R.C.o ≤ R.U l := h8 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.powerOf (-c) R.C.o :=
    h8 (-c) ▸ R.mono (iff_existsMatrix_zero.2 ((hc.existsMatrix_zero_top_zeroLe (X := l.fn287)).trans (existsMatrix_zero_top_unit (-c))))
  have window_eq_shift_sub : R.C.window φ (R.U l) = R.U l := by rwa [Closed2.window, Closed2.pow_unit_eq2, sup_eq_left]
  refine ⟨window_eq_shift_sub ▸ R.C.fintypeMemPowerOfPowMem φ _ (R.mem l), ⟨max φ c, (Closed2.powerOf_le_powerOf2 (le_max_left _ _) h6).trans low,
    high.trans (Closed2.powerOf_le_powerOf2 (neg_le_neg (le_max_right _ _)) h6)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : LatticeSystem.Sub.fn46 v (fun _ => R.U l) = R.U l := by
    rw [LatticeSystem.Sub.fn46, Finset.univ_unique, Finset.sup_singleton]
    exact LatticeSystem.Sub.map_one_matrix_eq (R.U l)
  have one : ∀ J, fn169 (X := l.fn287) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [fn169, v]
  have up := (ExistsMatrixGtZero.aux409 fun J => (one J).symm).trans
    (existsMatrix_zero_eqGt_window2 (X := fun _ => l.fn287) (t := fun _ => l.t) φ v ())
  have down := window2 (X := fun _ => l.fn287) (t := fun _ => l.t) (v := v) (fun _ => .aux409 one) floor
  rw [← window_eq_shift_sub, ← span, R.value]
  exact tendsto_eq_gt_div6 (down.gtZero14 d (full_eqGt_window φ v)) (up.gtZero14 d (floor.eq58 (full_top_zeroLe φ)))
    (tendsto_eq_gt_eqGt_div_sub_card d φ v fun _ => l)

end ImpSubFin
end CoreLib
