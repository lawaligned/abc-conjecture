module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn
public import Arithmetic.CoreLib.LatticeSystem.MapLeIffLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
open LatticeSystem.Sub
variable {A : GlobalSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem mem_aux_one_iff_mem {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (aux21 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, CoreLib.actOn A.M.W (eqOneZero ℚ e) z = fun k => z (e.symm k) :=
    actOn_eq_gt e.symm _ (by simp [eqOneZero]) fun k i hi => by simpa [eqOneZero, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem mem_flat_one_iff_elim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : CoreLib.actOn A.M.W (castMat ℚ (eqInrOne ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [actOn_eq_sum_smul, eqInrOne, Sum.inr.injEq]
  rw [mem_pullback_one_iff_actOn_mem_one, key]

private theorem mem_aux_one_iff_exists_elim_mem {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (aux50 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, CoreLib.actOn A.M.W (castMat ℚ (eqInlOne ι κ)) z = fun i => z (.inl i) :=
    actOn_eq_gt Sum.inl _ (by simp [eqInlOne]) (by simp +contextual [eqInlOne])
  simp only [mem_map_one_iff_exists_mem_one, key]

private def fromRowsOneDef [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def fromBlocksSubOne [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem injective_fromRows_mulVec [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (fromRowsOneDef t).mulVec := by
  intro x y h
  funext i
  simpa [fromRowsOneDef, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem injective_fromBlocks_mulVec [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (fromBlocksSubOne t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [fromBlocksSubOne, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [fromBlocksSubOne, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem castMat_one_matrix_eq_one [DecidableEq ι] : castMat ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem actOn_castMat_fromRows_eq [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    CoreLib.actOn A.M.W (castMat ℚ (fromRowsOneDef t)) x = Sum.elim (CoreLib.actOn A.M.W (castMat ℚ t) x) x := by
  rw [fromRowsOneDef, castMat, Matrix.fromRows_map, actOn_fromRows_eq_elim, ← castMat, ← castMat, castMat_one_matrix_eq_one, actOn_one_matrix_eq2]

private theorem actOn_castMat_fromBlocks_eq_elim_actOn_castMat [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    CoreLib.actOn A.M.W (castMat ℚ (fromBlocksSubOne t)) x =
      Sum.elim (CoreLib.actOn A.M.W (castMat ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : castMat ℚ (fromBlocksSubOne t) = Matrix.fromBlocks (castMat ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [fromBlocksSubOne, Matrix.one_apply]
  rw [e, actOn_fromBlocks_eq_elim_actOn_eq, actOn_sub_eq_sub_actOn, actOn_one_matrix_eq2, actOn_one_matrix_eq2, actOn_zero_eq_zero, add_zero, sub_eq_add_neg]

private theorem aux_fromRows_eq_aux [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux50 (aux23 (fromRowsOneDef t) S) = aux23 t S := by
  refine eq213 fun y => ?_
  rw [mem_aux_one_iff_exists_elim_mem]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, actOn_castMat_fromRows_eq]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [actOn_castMat_fromRows_eq, e]; rfl⟩⟩

private theorem flat_aux_fromBlocks_aux [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (aux23 (fromBlocksSubOne t) (aux51 S S')) = S ⊓ LatticeSystem.Sub.pullback (castMat ℚ t) S' := by
  refine eq213 fun x => ?_
  rw [mem_flat_one_iff_elim, mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_map_one_iff_exists_mem_one]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [actOn_castMat_fromBlocks_eq_elim_actOn_castMat] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : CoreLib.actOn A.M.W (castMat ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (CoreLib.actOn A.M.W (castMat ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [actOn_castMat_fromBlocks_eq_elim_actOn_castMat]
    simp

private theorem aux_fromCols_one_aux [DecidableEq ι] (S S' : A.M.Sub ι) :
    aux23 (Matrix.fromCols 1 1) (aux51 S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, CoreLib.actOn A.M.W (castMat ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [castMat, Matrix.fromCols_map, actOn_fromCols_eq_actOn, ← castMat, castMat_one_matrix_eq_one, actOn_one_matrix_eq2, actOn_one_matrix_eq2]
  refine eq213 fun x => ?_
  rw [mem_one_iff_exists_mem_one_exists, mem_map_one_iff_exists_mem_one]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem isUnit_and_eq_smul_castMat (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • castMat ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure TopUnitTop (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (aux51 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (aux21 e S)
  aux23 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (aux23 g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  aux50 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (aux50 S)

namespace TopUnitTop
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : TopUnitTop Q)
include hQ

theorem aux219 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [eq250 (GlobalSystem.flat _) S] at this

theorem bot2 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.aux23 (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.aux219 ⊥)
  rwa [GlobalSystem.aux23, LatticeSystem.Sub.bot_sub_map_eq] at this

theorem top3 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : GlobalSystem.aux21 e (⊤ : A.M.Sub ι) = ⊤ := eq213 fun x => iff_of_true (mem_aux_one_iff_mem.2 (mem_top_sub_one _)) (mem_top_sub_one x)
  exact e' ▸ hQ.perm e h

theorem aux410 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @top3 _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.aux219 ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [aux51, top_sub_oplus_top] at this
  exact hQ.top3 (Equiv.optionEquivSumPUnit α).symm this

theorem aux383 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (GlobalSystem.aux23 t S) := by
  classical
  exact aux_fromRows_eq_aux t S ▸ hQ.aux50 (hQ.aux23 _ (injective_fromRows_mulVec t) h)

theorem field135 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ LatticeSystem.Sub.pullback (castMat ℚ t) S') := by
  classical
  exact flat_aux_fromBlocks_aux t S S' ▸ hQ.flat (hQ.aux23 _ (injective_fromBlocks_mulVec t) (hQ.sum h h'))

theorem aux216 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : LatticeSystem.Struct70 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.bot2 ι
  | inf _ _ h h' =>
    have := hQ.field135 1 h h'
    rwa [castMat_one_matrix_eq_one, pullback_one_matrix_eq] at this
  | sup _ _ h h' =>
    rw [← aux_fromCols_one_aux]
    exact hQ.aux383 _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := isUnit_and_eq_smul_castMat t
    rw [map_smul_eq_map2 hc]
    exact hQ.aux383 t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := isUnit_and_eq_smul_castMat t
    have := hQ.field135 t' (hQ.aux410 _) h
    rwa [top_inf_eq, ← pullback_smul_eq_pullback hc] at this
end TopUnitTop

end GlobalSystem
end CoreLib
