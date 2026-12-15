module

public import Arithmetic.CoreLib.ImpSubFin.MapSubUnitEq
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_aux_one_iff_mem {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (aux21 e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, CoreLib.actOn A.M.W (eqOneZero ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [actOn_eq_sum_smul, eqOneZero, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem prodOne_eq_prodOne (d : DegreeFn A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.Struct70 S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.prodOneSubDimOf S' t' = d.prodOneSubDimOf S t := by
  have h₁ : S' = aux21 e S := LatticeSystem.Sub.ext fun x => (hm x).trans mem_aux_one_iff_mem.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.prodOne_aux_submatrix_symm e (Equiv.refl κ) hS]

def Pred10 (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, CoreLib.actOn A.M.W g x ∈ S.1 ∧ CoreLib.actOn A.M.W t' x = CoreLib.actOn A.M.W t (CoreLib.actOn A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem pred_iff_map_sub {g : Matrix ι ι' ℚ} : Pred10 g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ LatticeSystem.Sub.pullback (t' - t * g) ⊥ := by
  rw [LatticeSystem.Sub.map_le_iff_le_pullback]
  simp only [Pred10, LatticeSystem.Sub.mem_one_of_le_iff, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_mul_eq_actOn2, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem pred_aux_submatrix_symm (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    Pred10 g (aux21 e S') (t'.submatrix id e.symm) S t ↔ Pred10 (g.submatrix id e) S' t' S t := by
  simp only [Pred10, mem_aux_one_iff_mem, actOn_submatrix_eq_actOn, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem pred_aux_submatrix_symm_iff_pred_submatrix (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    Pred10 g S' t' (aux21 e S) (t.submatrix id e.symm) ↔ Pred10 (g.submatrix e id) S' t' S t := by
  simp only [Pred10, mem_aux_one_iff_mem, actOn_submatrix_eq_actOn, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section Pred2
variable {ι ι' κ κ' : ℕ → Type}

def Pred11 (σ : UltrafilterFilterLe) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (g J) (Real.exp (ε * σ.u J))

theorem _root_.CoreLib.UltrafilterFilterLe.zero_lt2 (σ : UltrafilterFilterLe) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoAtTop2.eventually_gt_atTop 0

theorem pred28 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : Pred11 σ g := by
  intro ε hε
  filter_upwards [σ.zero_lt2] with J tendstoAtTop k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem pred_eq_gt_selMat (f : ∀ J, ι J → ι' J) : Pred11 σ fun J => selMat ℚ (f J) :=
  pred28 fun J k i => by unfold selMat; split_ifs <;> simp

theorem pred_zero9 : Pred11 σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := pred28 fun J k i => by simp

theorem Pred11.sub6 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Pred11 σ g) : Pred11 σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J tendstoAtTop k i => by simpa using tendstoAtTop k i

theorem Pred11.pred_eq_gt_fromRows {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : Pred11 σ g)
    (h' : Pred11 σ g') : Pred11 σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J tendstoAtTop hJ' k i
  cases k with
  | inl k => exact tendstoAtTop k i
  | inr k => exact hJ' k i

theorem Pred11.pred_eq_gt_submatrix {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Pred11 σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : Pred11 σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ tendstoAtTop _ _ => tendstoAtTop _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def Pred2 (σ : UltrafilterFilterLe) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, Pred11 σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), Pred10 (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_pred {l' l : ImpSubFin A σ} : l' ≤ l ↔ Pred2 σ l'.S l'.t l.S l.t := by
  simp only [Pred2, pred_iff_map_sub]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem pred_eq_gt_aux (e : ∀ J, ι' J ≃ κ' J) :
    Pred2 σ (fun J => aux21 (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ Pred2 σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.pred_eq_gt_submatrix (fun _ => id) fun J => e J, h.mono fun J => (pred_aux_submatrix_symm (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.pred_eq_gt_submatrix (fun _ => id) fun J => (e J).symm, h.mono fun J tendstoAtTop => (pred_aux_submatrix_symm (e J)).2 ?_⟩
    simpa using tendstoAtTop

theorem pred_eq_gt_aux_eq_gt_submatrix (e : ∀ J, ι J ≃ κ J) :
    Pred2 σ S' t' (fun J => aux21 (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ Pred2 σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.pred_eq_gt_submatrix (fun J => e J) fun _ => id, h.mono fun J => (pred_aux_submatrix_symm_iff_pred_submatrix (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.pred_eq_gt_submatrix (fun J => (e J).symm) fun _ => id, h.mono fun J tendstoAtTop => (pred_aux_submatrix_symm_iff_pred_submatrix (e J)).2 ?_⟩
    simpa using tendstoAtTop

theorem ofData_le_iff_pred {w r n} {l : ImpSubFin A σ} : ofData S t w r n ≤ l ↔ Pred2 σ S t l.S l.t :=
  le_iff_pred.trans (pred_eq_gt_aux _)

theorem le_ofData_iff_pred {w r n} {l : ImpSubFin A σ} : l ≤ ofData S t w r n ↔ Pred2 σ l.S l.t S t :=
  le_iff_pred.trans (pred_eq_gt_aux_eq_gt_submatrix _)

theorem ofData_impSub_le_ofData {w r n w' r' n'} : (ofData S' t' w' r' n' : ImpSubFin A σ) ≤ ofData S t w r n ↔ Pred2 σ S' t' S t :=
  ofData_le_iff_pred.trans (pred_eq_gt_aux_eq_gt_submatrix _)

theorem sub_le_iff_pred {φ : ℝ} {l : ImpSubFin A σ} : fn210 (-φ) o ≤ l ↔
    Pred2 σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => zeroLeExp (σ.u J) (-φ) • 1) l.S l.t :=
  le_iff_pred.trans (pred_eq_gt_aux (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => zeroLeExp (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem sub_le_ofData_impSub {φ : ℝ} {w r n} : fn210 (-φ) o ≤ (ofData S t w r n : ImpSubFin A σ) ↔
    Pred2 σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => zeroLeExp (σ.u J) (-φ) • 1) S t :=
  sub_le_iff_pred.trans (pred_eq_gt_aux_eq_gt_submatrix _)

theorem prodOne_ofData_impSub_ofData (d : DegreeFn A) {w r n} (J : ℕ) :
    d.prodOneSubDimOf ((ofData S t w r n : ImpSubFin A σ).S J) ((ofData S t w r n : ImpSubFin A σ).t J) = d.prodOneSubDimOf (S J) (t J) :=
  d.prodOne_aux_submatrix_symm (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end Pred2

section Window
variable {κ : Type} [Fintype κ]

theorem mem_iInf_one_iff_eq_gt (l : κ → ImpSubFin A σ) (J : ℕ) (x) :
    x ∈ (iInf2 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [iInf2, LatticeSystem.Sub.mem_oplus_one_iff_eq_gt_inl, ← Finset.inf_univ_eq_iInf, and_iff_left (LatticeSystem.Sub.mem_top_sub_one _)]
  refine (LatticeSystem.Sub.mem_inf_one_iff (M := A.M.toLatticeSystem)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.trans ?_
  congr! 1
  funext a
  simp [CoreLib.actOn]

variable {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)

theorem tendsto_eq_gt_prodOne2 (φ : ℝ) (l : κ → ImpSubFin A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.prodOneSubDimOf (aux51 (S J) ⊤) (Matrix.fromCols (t J) (zeroLeExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toSubUnitFintype.fn269 (R.C.window φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : LatticeSystem.Sub.fn46 (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => LatticeSystem.Sub.map_one_matrix_eq (R.U (l i)) ▸ congrArg (LatticeSystem.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendsto_eq_gt_prodOne_iInf_fromCols_div d φ _ l).congr fun J => ?_
  congr 1
  refine (prodOne_eq_prodOne d ((e J).sumCongr (Equiv.refl Unit)) (struct_iInf2 l J) (fun x => ?_) ?_).symm
  · rw [mem_iInf_one_iff_eq_gt, LatticeSystem.Sub.mem_oplus_one_iff_eq_gt_inl, and_iff_left (LatticeSystem.Sub.mem_top_sub_one _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [fromColsEqGt, ht, Matrix.fromCols]

theorem tendsto_eq_gt_prodOne3 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.prodOneSubDimOf (aux51 (S J) ⊤) (Matrix.fromCols (t J) (zeroLeExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toSubUnitFintype.fn269 (R.C.window φ (R.U (ofData S t w r n))))) := by
  have h := tendsto_eq_gt_prodOne2 R φ (fun _ : Unit => ofData S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ mem_aux_one_iff_mem.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem tendsto_eq_gt_prodOne_aux_top_fromCols (φ : ℝ) (l l' : ImpSubFin A σ) :
    Tendsto (fun J => d.prodOneSubDimOf (aux51 (aux51 (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (zeroLeExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toSubUnitFintype.fn269 (R.C.window φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendsto_eq_gt_prodOne2 R φ (fun b => cond b l l') e (fun J => aux51 (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end ImpSubFin
end CoreLib
