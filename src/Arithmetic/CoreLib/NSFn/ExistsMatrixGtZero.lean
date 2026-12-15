module

public import Arithmetic.CoreLib.NSFn.UltrafilterFilterLe
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace NSFn5
open GlobalSystem LatticeSystem.Sub Matrix

structure Struct14 (A : GlobalSystem) (σ : UltrafilterFilterLe) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.Struct70 (S J)
  field125 : Mul2 σ fun J => Fintype.card (ι J)
attribute [instance] Struct14.fin

variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace Struct14
abbrev MatrixTheoremStruct (X : Struct14 A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem mul_eq_gt_card (X Y : Struct14 A σ) : Mul2 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.field125.add Y.field125
theorem mul_eq_gt_card2 (X : κ → Struct14 A σ) : Mul2 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using Mul2.aux16 Finset.univ fun i => (X i).field125

@[reducible] def top (A : GlobalSystem) (σ : UltrafilterFilterLe) (ρ : Type) [Fintype ρ] : Struct14 A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => struct_top_sub, mul_eq_gt σ _⟩
@[reducible] def eqGtEqGt2 (X Y : Struct14 A σ) : Struct14 A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => aux51 (X.S J) (Y.S J), fun J => struct_aux2 (X.word J) (Y.word J), mul_eq_gt_card X Y⟩
@[reducible] def fn5 (X : κ → Struct14 A σ) : Struct14 A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).pullback (selMat ℚ (Sigma.mk i)),
    fun J => struct_iInf fun i => struct_pullback_sub _ ((X i).word J), mul_eq_gt_card2 X⟩

theorem mem_one_iff_eq_gt_mem_one {X : κ → Struct14 A σ} {J : ℕ} {x} :
    x ∈ ((fn5 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (mem_inf_one_iff (M := A.M.toLatticeSystem)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact mem_pullback_selMat_one
end Struct14

def fn86 {X : κ → Struct14 A σ} (t : ∀ i, (X i).MatrixTheoremStruct ρ) : (Struct14.fn5 X).MatrixTheoremStruct ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem actOn_eq_gt_one {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    actOn A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, actOn A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [actOn_eq_sum_smul, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem actOn_eq_sum_actOn_eq_gt {X : κ → Struct14 A σ} (t : ∀ i, (X i).MatrixTheoremStruct ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    actOn A.M.W (fn86 t J) x = ∑ i, actOn A.M.W (t i J) fun a => x ⟨i, a⟩ := actOn_eq_gt_one (fun i => t i J) x

open Classical in
def zeroLeSubSmul (σ : UltrafilterFilterLe) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := zeroLeExp (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem zeroLe_eq_zeroLe_sub (φ : ℝ) (J : ℕ) (k j : ρ) : zeroLeSubSmul σ ρ φ J k j = if k = j then zeroLeExp (σ.u J) (-φ) else 0 := by
  simp [zeroLeSubSmul, one_apply]

theorem actOn_zeroLe_eq_zeroLe (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : actOn A.M.W (zeroLeSubSmul σ ρ φ J) x = zeroLeExp (σ.u J) (-φ) • x := by
  classical
  rw [zeroLeSubSmul, smul_eq_smul40, actOn_one_matrix_eq2]

def ExistsMatrixGtZero (a : ℝ) (X' : Struct14 A σ) (t' : X'.MatrixTheoremStruct ρ) (X : Struct14 A σ) (t : X.MatrixTheoremStruct ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, GtZeroFilter σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    actOn A.M.W (g J) x ∈ (X.S J).1 ∧ actOn A.M.W (t' J) x = actOn A.M.W (t J) (actOn A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : Struct14 A σ} {t : X.MatrixTheoremStruct ρ} {t' : X'.MatrixTheoremStruct ρ} {t'' : X''.MatrixTheoremStruct ρ} {s : Y.MatrixTheoremStruct ρ}

theorem ExistsMatrixGtZero.existsMatrix_zero (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ actOn A.M.W (t' J) x = actOn A.M.W (t J) (x ∘ f J)) : ExistsMatrixGtZero 0 X' t' X t :=
  ⟨_, gtZero_zero_eq_gt_selMat f, .of_forall fun J x hx => by simpa only [actOn_selMat_eq_comp] using h J x hx⟩

theorem ExistsMatrixGtZero.aux409 {t t' : X.MatrixTheoremStruct ρ} (h : ∀ J, t' J = t J) : ExistsMatrixGtZero 0 X t' X t :=
  .existsMatrix_zero (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem ExistsMatrixGtZero.aux37 (X : Struct14 A σ) (t : X.MatrixTheoremStruct ρ) : ExistsMatrixGtZero 0 X t X t := .aux409 fun _ => rfl

theorem ExistsMatrixGtZero.mono (h : ExistsMatrixGtZero a X' t' X t) (le : a ≤ b) : ExistsMatrixGtZero b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem ExistsMatrixGtZero.trans' (h' : ExistsMatrixGtZero a X'' t'' X' t') (h : ExistsMatrixGtZero b X' t' X t) : ExistsMatrixGtZero (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.field125 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [actOn_mul_eq_actOn2, e']
  exact h _ m'

theorem ExistsMatrixGtZero.trans (h' : ExistsMatrixGtZero a X'' t'' X' t') (h : ExistsMatrixGtZero 0 X' t' X t) : ExistsMatrixGtZero a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem ExistsMatrixGtZero.trivObj : ExistsMatrixGtZero a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, gtZero_eq_gt_zero, .of_forall fun J x _ => by simp⟩

theorem ExistsMatrixGtZero.add {t₁ t₂ : X'.MatrixTheoremStruct ρ} (h₁ : ExistsMatrixGtZero a X' t₁ X t) (h₂ : ExistsMatrixGtZero a X' t₂ X t) :
    ExistsMatrixGtZero a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [actOn_add_eq_actOn_add_actOn, actOn_add_eq_actOn_add_actOn, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem ExistsMatrixGtZero.aux16 {I : Type} (s : Finset I) {t' : I → X'.MatrixTheoremStruct ρ} (h : ∀ i, ExistsMatrixGtZero a X' (t' i) X t) :
    ExistsMatrixGtZero a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ExistsMatrixGtZero.trivObj
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem ExistsMatrixGtZero.aux453 {t t' : X.MatrixTheoremStruct ρ} {c : ℕ → ℚ} (hc : GtZeroFilterAbsLe σ a c) (h : ∀ J, t' J = c J • t J) :
    ExistsMatrixGtZero a X t' X t := by
  refine ⟨_, add_zero a ▸ (gtZero_zero_eq_gt_selMat fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, smul_eq_smul40, smul_eq_smul40, actOn_selMat_eq_comp, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem ExistsMatrixGtZero.mul [Fintype ρ] (h : ExistsMatrixGtZero a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    ExistsMatrixGtZero a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J tendstoAtTop x hx => ⟨(tendstoAtTop x hx).1, by rw [actOn_mul_eq_actOn2, actOn_mul_eq_actOn2, (tendstoAtTop x hx).2]⟩⟩

theorem ExistsMatrixGtZero.smul (h : ExistsMatrixGtZero a X' t' X t) (c : ℕ → ℚ) : ExistsMatrixGtZero a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J tendstoAtTop x hx => ⟨(tendstoAtTop x hx).1, by rw [smul_eq_smul40, smul_eq_smul40, (tendstoAtTop x hx).2]⟩⟩

theorem ExistsMatrixGtZero.eqGtEqGt2 (h' : ExistsMatrixGtZero a X' t' X t) (h'' : ExistsMatrixGtZero a X'' t'' X t) :
    ExistsMatrixGtZero a (X'.eqGtEqGt2 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.gtZero_eq_gt_fromCols n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := mem_oplus_one_iff_eq_gt_inl.1 hx
  rw [actOn_fromCols_eq_actOn, actOn_fromCols_eq_actOn, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem ExistsMatrixGtZero.fn5 {X' : κ → Struct14 A σ} {t' : ∀ i, (X' i).MatrixTheoremStruct ρ} (h : ∀ i, ExistsMatrixGtZero a (X' i) (t' i) X t) :
    ExistsMatrixGtZero a (Struct14.fn5 X') (fn86 t') X t := by
  choose g n h using h
  refine ⟨_, GtZeroFilter.fn5 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [actOn_eq_sum_actOn_eq_gt, actOn_eq_gt_one fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (Struct14.mem_one_iff_eq_gt_mem_one.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (Struct14.mem_one_iff_eq_gt_mem_one.1 hx i)).2⟩

theorem ExistsMatrixGtZero.eq_gt6 (X Y : Struct14 A σ) (t : X.MatrixTheoremStruct ρ) (s : Y.MatrixTheoremStruct ρ) :
    ExistsMatrixGtZero 0 X t (X.eqGtEqGt2 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (gtZero_zero_eq_gt_selMat fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).gtZero_eq_gt_transpose, .of_forall fun J x hx => ?_⟩
  have e : actOn A.M.W (selMat ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [actOn_eq_sum_smul, selMat]
  rw [e, actOn_fromCols_eq_actOn]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem ExistsMatrixGtZero.existsMatrix_zero_eqGt_eq (X Y : Struct14 A σ) (t : X.MatrixTheoremStruct ρ) (s : Y.MatrixTheoremStruct ρ) :
    ExistsMatrixGtZero 0 Y s (X.eqGtEqGt2 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (gtZero_zero_eq_gt_selMat fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).gtZero_eq_gt_transpose, .of_forall fun J x hx => ?_⟩
  have e : actOn A.M.W (selMat ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [actOn_eq_sum_smul, selMat]
  rw [e, actOn_fromCols_eq_actOn]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem ExistsMatrixGtZero.fn120 (X : κ → Struct14 A σ) (t : ∀ i, (X i).MatrixTheoremStruct ρ) (i : κ) : ExistsMatrixGtZero 0 (X i) (t i) (Struct14.fn5 X) (fn86 t) := by
  classical
  refine ⟨_, (gtZero_zero_eq_gt_selMat fun J => Sigma.mk (β := fun i => (X i).ι J) i).gtZero_eq_gt_transpose, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => actOn A.M.W (selMat ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [actOn_eq_sum_smul, selMat]
    · simp [actOn_eq_sum_smul, selMat, h]
  rw [actOn_eq_sum_actOn_eq_gt, Struct14.mem_one_iff_eq_gt_mem_one]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end NSFn5
end CoreLib
