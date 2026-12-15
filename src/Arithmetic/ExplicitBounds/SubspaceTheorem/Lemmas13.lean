import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa6
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Matrix Module

theorem oneLt_eq_succAbove {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    oneLtOne (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [oneLtOne, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem sum_eq_add_one {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, fn28 (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (oneLtOne (N := m + 1) j i) := by
    ext b i
    simp [oneLt_eq_succAbove]
  rw [h]
  simp only [fn28, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem eq_add_one_eq {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : fn28 (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, sum_eq_add_one]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem eq_add_one_ne {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : fn28 (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, fn94⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, fn94⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h6 : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply h6
  rw [← sum_eq_add_one, h0]
  simp

theorem fieldLe2 : FieldLeImp := by
  intro N F _ hN y hy ξ hξ x2
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have h6 : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v fn94
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact fn94 b
  have x3 := hmem ξ x2
  have hxk := hmem (fn28 (N := m + 1) y) (eq_add_one_eq y)
  have h8 : (⟨ξ, x3⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h8).1 h6 ⟨_, hxk⟩
  have hc' : c • ξ = fn28 (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply eq_add_one_ne y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end ExplicitBounds2.SubspaceTheorem2
