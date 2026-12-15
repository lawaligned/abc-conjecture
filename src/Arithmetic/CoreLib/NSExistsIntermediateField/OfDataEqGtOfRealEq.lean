module

public import Arithmetic.CoreLib.NSExistsIntermediateField.FieldPullbackOneEq

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace CoreLib.NSExistsIntermediateField
open LatticeSystem FinSystem
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem le_and_map_eq [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def ExistsIntermediateFieldFintype (M : LatticeSystem.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), Struct15 b S X

theorem Struct15.existsIntermediate {M : LatticeSystem.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : Struct15 b S X) :
    ExistsIntermediateFieldFintype M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : FinSystem.{u} K} [Fintype ι] [Fintype κ]

theorem card2 {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem fintype_and_fintype (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), Struct15 b S X → dimOf X = Fintype.card n * r := by
  by_cases hS : ExistsIntermediateFieldFintype M.toLatticeSystem S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.existsIntermediate).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨dimOf (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.eq174 k
  have := card2 b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (card2 c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def fn115 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (fintype_and_fintype S).choose

theorem Struct15.dimOf_eq_dimOf3 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : Struct15 b S X) :
    dimOf X = Fintype.card n * fn115 S := (fintype_and_fintype S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem and10 {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : ExistsIntermediateFieldFintype M.toLatticeSystem S) (hT : ExistsIntermediateFieldFintype M.toLatticeSystem T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      Struct15 b S X ∧ Struct15 b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := le_and_map_eq t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem existsIntermediate_field_one {M : LatticeSystem.{u} K} (A : M.Sub ι) : ExistsIntermediateFieldFintype M (field31 K' A.1) :=
  (Struct15.field31 (Module.finBasis K (⊥ : IntermediateField K K')) A).existsIntermediate

theorem botMem_tensor_eq_gt (M : FinSystem.{u} K) : Bot_memFintypeBot K' (K' ⊗[K] M.W) fun _ => {S | ExistsIntermediateFieldFintype M.toLatticeSystem S} where
  bot_mem _ _ := (Struct15.bot_bot (Module.finBasis K (⊥ : IntermediateField K K'))).existsIntermediate
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := and10 hA hB 0
    exact (hX.aux41 hY).existsIntermediate
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := and10 hA hB 0
    exact (hX.aux20 hY).existsIntermediate
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := and10 hA (existsIntermediate_field_one ⊥) t
    exact (hX.map s).existsIntermediate
  fintypeMatrixMemImpComap t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := and10 (existsIntermediate_field_one ⊥) hB t
    exact (hY.pullback s).existsIntermediate

variable (K') in
def ofDataTensorEq (M : FinSystem.{u} K) : LatticeSystem.{u} K' := LatticeSystem.ofData (K' ⊗[K] M.W) (fun _ => {S | ExistsIntermediateFieldFintype M.toLatticeSystem S}) (botMem_tensor_eq_gt M)

theorem le220 {S T : (ofDataTensorEq K' M).Sub ι} (h : S ≤ T) : fn115 (M := M) S.1 ≤ fn115 (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := and10 S.2 T.2 0
  have := dimOf_le_dimOf2 ((hX.le_iff_le3 hY).1 h)
  rw [hX.dimOf_eq_dimOf3, hY.dimOf_eq_dimOf3] at this
  exact le_of_mul_le_mul_left this (card2 b)

theorem eq_map_one_sub (t : Matrix κ ι K') (S : (ofDataTensorEq K' M).Sub ι) (T : (ofDataTensorEq K' M).Sub κ) :
    fn115 (M := M) (S.map t ⊔ T).1 - fn115 (M := M) T.1 = fn115 (M := M) S.1 - fn115 (M := M) (S ⊓ T.pullback t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := and10 S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (eqGtLeftMulMatrix b s) X Y)
  rw [rel_toReal_eq_dimOf le_sup_right, ← M.fintypeSubRelEqRel, rel_toReal_eq_dimOf inf_le_left, ((hX.map s).aux20 hY).dimOf_eq_dimOf3,
    (hX.aux41 (hY.pullback s)).dimOf_eq_dimOf3, hX.dimOf_eq_dimOf3, hY.dimOf_eq_dimOf3, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (card2 b).ne' e

theorem fintypeSub_ofData_eq_gt (M : FinSystem.{u} K) : FintypeSubLe (ofDataTensorEq K' M)
    fun S T => ENNReal.ofReal (fn115 (M := M) S.1 - fn115 (M := M) (S ⊓ T).1) where
  rel2 h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  fintypeSubRelEqRel A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (le220 h')) (sub_nonneg.2 (le220 h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, eq_map_one_sub]

variable (K') in
def ofDataEqGtOfRealEq (M : FinSystem.{u} K) : LatticeSystemRelFintypeSubImp.{u} K' :=
  LatticeSystemRelFintypeSubImp.ofData (ofDataTensorEq K' M) (fun S T => ENNReal.ofReal (fn115 (M := M) S.1 - fn115 (M := M) (S ⊓ T).1)) (fintypeSub_ofData_eq_gt M)

variable (K') in
def eqOneMap_sup' (M : FinSystem.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((ofDataEqGtOfRealEq K' M).toLatticeSystem.Sub ι) where
  toFun A := ⟨field31 K' A.1, existsIntermediate_field_one A⟩
  map_sup' A B := Subtype.ext (field_one_eq_field_one_field_one A B)
  map_inf' A B := Subtype.ext (field_one_eq_field A B)
  map_top' := Subtype.ext (field_top_sub_one (M := M.toLatticeSystem))
  map_bot' := Subtype.ext (field_bot_sub_one (M := M.toLatticeSystem))

theorem eqOne_map_eq_eqOne_map_algebraMap (t : Matrix κ ι K) (A : M.Sub ι) :
    eqOneMap_sup' K' M κ (A.map t) = (eqOneMap_sup' K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (field_map_one_eq t A)

theorem eqOne_pullback_eq_eqOne (t : Matrix κ ι K) (B : M.Sub κ) :
    eqOneMap_sup' K' M ι (B.pullback t) = (eqOneMap_sup' K' M κ B).pullback (t.map (algebraMap K K')) := Subtype.ext (field_pullback_one_eq t B)

theorem card_mul_ofData_rel {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (ofDataEqGtOfRealEq K' M).toLatticeSystem.Sub ι} {X : M.Sub (ι × n)} (h : Struct15 b S.1 X) :
    Fintype.card n * ((ofDataEqGtOfRealEq K' M).rel S ⊥).toReal = dimOf X := by
  have h₀ : fn115 (M := M) (⊥ : (ofDataTensorEq K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((Struct15.bot_bot b).dimOf_eq_dimOf3.symm.trans dimOf_bot_sub_eq)).resolve_left (card2 b).ne'
  have h₁ : fn115 (M := M) (⊥ : (ofDataTensorEq K' M).Sub ι).1 ≤ fn115 (M := M) S.1 := le220 (bot_le (a := S))
  rw [h.dimOf_eq_dimOf3]
  change _ * (ENNReal.ofReal (fn115 (M := M) S.1 - fn115 (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem card_mul_ofData_rel_eqOne_map_bot {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((ofDataEqGtOfRealEq K' M).rel ((eqOneMap_sup' K' M ι A).map (t.map F.val)) ⊥).toReal =
      dimOf (M := M) ((Sub.piProd fun _ : n => A).map (eqGtLeftMulMatrix b t)) := card_mul_ofData_rel ((Struct15.field31 b A).map t)

theorem ofData_rel_eqOne_bot (A : M.Sub ι) : ((ofDataEqGtOfRealEq K' M).rel (eqOneMap_sup' K' M ι A) ⊥).toReal = dimOf A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (card2 b).ne' ?_
  rw [card_mul_ofData_rel (S := eqOneMap_sup' K' M ι A) (Struct15.field31 b A), dimOf_piProd_sub_eq]
  simp

theorem eq_eqOne_map (S : (ofDataEqGtOfRealEq K' M).toLatticeSystem.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (eqOneMap_sup' K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.eq_field_one_map⟩

theorem rel_ne6 (S T : (ofDataEqGtOfRealEq K' M).toLatticeSystem.Sub ι) : (ofDataEqGtOfRealEq K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end CoreLib.NSExistsIntermediateField
