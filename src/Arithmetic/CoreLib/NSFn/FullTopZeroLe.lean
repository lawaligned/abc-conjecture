module

public import Arithmetic.CoreLib.NSFn.ExistsMatrixGtZero
public import Arithmetic.CoreLib.DegreeFn.StructBoxProd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace NSFn5
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : DegreeFn A)
  {a : ℝ} {X X' : Struct14 A σ} {t : X.MatrixTheoremStruct ρ} {t' : X'.MatrixTheoremStruct ρ}

def fn269 (X : Struct14 A σ) (t : X.MatrixTheoremStruct ρ) (J : ℕ) : ℝ := d.prodOneSubDimOf (X.S J) (t J)

def Full (X : Struct14 A σ) (t : X.MatrixTheoremStruct ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem ExistsMatrixGtZero.eq58 (h : ExistsMatrixGtZero a X' t' X t) (full : Full X' t') : Full X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem dimOf_top_sub_eq (A : GlobalSystem) (ρ : Type) [Fintype ρ] : FinSystem.dimOf (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FinSystem.dimOf_top_sub_eq, A.mass, mul_one]

theorem ExistsMatrixGtZero.gtZero_eq_gt_add (h : ExistsMatrixGtZero a X' t' X t) (full : Full X' t') :
    GtZeroFilterLeAdd σ (fn269 d X' t') fun J => fn269 d X t J + Fintype.card ρ * a * σ.u J := by
  have h6 := h.eq58 full
  obtain ⟨g, n, h⟩ := h
  refine .aux164 (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, h6, n ε hε, (X.field125.add X'.field125).mulLog_le_mul_mul_mul hε] with J h full h6 n mulLogMul
  have := d.aux18 (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (map_le_iff_le.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_mul_eq_actOn2, (h x hx).2, sub_self])
    (full.trans h6.symm)
  rw [h6, dimOf_top_sub_eq, Real.log_exp] at this
  unfold fn269
  linarith

theorem ExistsMatrixGtZero.aux142 (h : ExistsMatrixGtZero a X' t' X t) (full : Full X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => fn269 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => fn269 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.gtZero_eq_gt_add d full).aux142 h' (by simpa only [add_div] using h''.add (tendsto_eq_gt_mul_div σ _))

theorem ExistsMatrixGtZero.gtZero14 (h : ExistsMatrixGtZero 0 X' t' X t) (full : Full X' t') : GtZeroFilterLeAdd σ (fn269 d X' t') (fn269 d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.gtZero_eq_gt_add d full

theorem gtZero_eq_gt_add_eqGt_eq_gt {s : X'.MatrixTheoremStruct ρ'} (w : X'.MatrixTheoremStruct ρ) (full : Full X t) (h6 : Full X' s) :
    GtZeroFilterLeAdd σ (fun J => fn269 d X t J + fn269 d X' s J) (fn269 d (X.eqGtEqGt2 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, h6, (X.field125.add X'.field125).mulLog_le_mul_mul_mul hε] with J full h6 mulLogMul
  have := d.fn103 (X.word J) (X'.word J) (w J) full h6
  unfold fn269
  linarith

theorem prodOne_eq_prodOne {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.Struct70 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.prodOneSubDimOf S' t' = d.prodOneSubDimOf S t := by
  have key : ∀ z : ι → A.M.W, actOn A.M.W (eqOneZero ℚ e) z = fun k => z (e.symm k) :=
    actOn_eq_gt e.symm _ (fun k => by simp [eqOneZero]) fun k i h => by simp [eqOneZero, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = aux21 e S := eq213 fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.prodOne_aux_submatrix_symm e (Equiv.refl ρ) hS]

theorem full_top_zeroLe (φ : ℝ) : Full (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) := .of_forall fun J => by
  classical
  rw [zeroLeSubSmul, map_smul_eq_map2 (zero_lt_zeroLe _ _).ne'.isUnit, LatticeSystem.Sub.map_one_matrix_eq]

theorem tendsto_eq_gt_top (φ : ℝ) :
    Tendsto (fun J => fn269 d (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_eq_gt_log_zeroLe_div σ (-φ)).const_mul _).congr fun J => ?_
  have pos := zero_lt_zeroLe (σ.u J) (-φ)
  rw [fn269, zeroLeSubSmul, d.prodOne_smul_eq_prodOne struct_top_sub _ pos.ne', d.prodOne_one_matrix_eq struct_top_sub, LatticeSystem.Sub.map_one_matrix_eq, dimOf_top_sub_eq, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem ExistsMatrixGtZero.aux375 (t : X.MatrixTheoremStruct ρ) (ϑ r3 : ℝ) :
    ExistsMatrixGtZero (r3 - ϑ) X (fun J => zeroLeExp (σ.u J) r3 • t J) X fun J => zeroLeExp (σ.u J) ϑ • t J :=
  .aux453 ((gtZero_eq_gt_zeroLe σ r3).mul (gtZero_sub_eq_gt σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (zero_lt_zeroLe _ _).ne']

theorem existsMatrix_sub_top_zeroLe (φ φ' : ℝ) : ExistsMatrixGtZero (φ - φ') (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ') (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) := by
  classical
  exact (ExistsMatrixGtZero.aux375 (X := Struct14.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem GtZeroFilter.existsMatrix_zero_top_zeroLe {c : ℝ} (h : GtZeroFilter σ c t) : ExistsMatrixGtZero 0 X t (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ (-c)) := by
  refine ⟨_, (h.smul (gtZero_sub_eq_gt σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨mem_top_sub_one _, ?_⟩⟩
  rw [actOn_zeroLe_eq_zeroLe, smul_eq_smul40, smul_smul, mul_inv_cancel₀ (zero_lt_zeroLe _ _).ne', one_smul]

theorem tendsto_eq_gt_div13 {φ φ' : ℝ} (h : ExistsMatrixGtZero 0 (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ) X t)
    (h' : ExistsMatrixGtZero 0 X t (Struct14.top A σ ρ) (zeroLeSubSmul σ ρ φ')) :
    Tendsto (fun J => fn269 d X t J / σ.u J) σ.𝒰 (𝓝 (fn139 σ.𝒰 fun J => fn269 d X t J / σ.u J)) :=
  tendsto_eq_gt_div_eq_gt_div (h.gtZero14 d (full_top_zeroLe φ)) (h'.gtZero14 d (h.eq58 (full_top_zeroLe φ)))
    (tendsto_eq_gt_top d φ) (tendsto_eq_gt_top d φ')

end NSFn5
end CoreLib
