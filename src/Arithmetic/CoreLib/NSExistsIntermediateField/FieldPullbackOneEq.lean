module

public import Arithmetic.CoreLib.NSExistsIntermediateField.CoordOfLinFormOne

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace CoreLib.NSExistsIntermediateField
open LatticeSystem
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def field31 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coordOf l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, coordOf_smul_eq_coordOf] using hy _

omit [Fintype ι] in
theorem oneOne_mem_field {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    one_one K' x ∈ field31 K' A := fun l => by simp only [one_one, coordOf_tensor_eq_smul]; exact A.smul_mem (l 1) hx

structure Struct15 {M : LatticeSystem.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  memOneInj : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, coordOfLinFormOne b π y ∈ X.1

namespace Struct15
section PP
variable {M : LatticeSystem.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem le_iff_le3 (h : Struct15 b S X) (h' : Struct15 b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => mem20 b fun π => h'.memOneInj _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := one_eq_one_of_exists F K'
  rw [← coordOf_inj_eq b π hπ x]
  exact h'.ret_mem _ (l (h.memOneInj x hx)) π

theorem eq257 (h : Struct15 b S X) (h' : Struct15 b S' X) : S = S' :=
  le_antisymm ((h.le_iff_le3 h').2 le_rfl) ((h'.le_iff_le3 h).2 le_rfl)

theorem eq174 (h : Struct15 b S X) (h' : Struct15 b S X') : X = X' :=
  le_antisymm ((h.le_iff_le3 h').1 le_rfl) ((h'.le_iff_le3 h).1 le_rfl)

theorem bot_bot (b : Module.Basis n K F) : Struct15 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.mem_bot_sub_one_iff_eq_zero.1 hx, inj_zero_imp_eq]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, coordOf_zero_imp_tensor]; exact zero_mem _⟩

theorem aux41 (h : Struct15 b S X) (h' : Struct15 b S' X') : Struct15 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.memOneInj x hx.1, h'.memOneInj x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem aux20 (h : Struct15 b S X) (h' : Struct15 b S' X') : Struct15 b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.mem_one_iff_exists_mem_one_exists.1 hx
    rw [aux124]
    exact Submodule.add_mem_sup (h.memOneInj a ha) (h'.memOneInj a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [coordOf_add_eq_coordOf]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : Struct15 b S X) (t : Matrix κ ι F) :
    Struct15 b (S.map (actOn _ (t.map (algebraMap F K')))) (X.map (eqGtLeftMulMatrix b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.memOneInj x hx, (inj_actOn_eqGt_eq b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (coordOf_actOn_tensor_map b π t y).symm⟩

theorem pullback (h : Struct15 b T Y) (t : Matrix κ ι F) :
    Struct15 b (T.comap (actOn _ (t.map (algebraMap F K')))) (Y.pullback (eqGtLeftMulMatrix b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← inj_actOn_eqGt_eq]; exact h.memOneInj _ hx,
    fun y hy π => by rw [Sub.mem_pullback_one_iff_actOn_mem_one, ← coordOf_actOn_tensor_map]; exact h.ret_mem _ hy π⟩

theorem field31 (b : Module.Basis n K F) (A : M.Sub ι) : Struct15 b (field31 K' A.1) (Sub.piProd fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.mem_piProd_one_iff_eq_gt.2 fun l => hy (linForm b π l)⟩
  rw [inj_eq_sum_algebraMap]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (oneOne_mem_field (Sub.mem_piProd_one_iff_eq_gt.1 hx l))

theorem eq_field_one_map [DecidableEq ι] (h : Struct15 b S X) :
    S = (NSExistsIntermediateField.field31 K' X.1).map (actOn _ ((eqGtEqOneZero b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem20 b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, oneOne_mem_field (h.ret_mem y hy π), actOn_tensor_eqGt_map b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => mem20 b fun π => ?_
    rw [inj_eq_sum_algebraMap]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, actOn_tensor_eqGt_map]
    exact h.memOneInj _ (hy (linForm b π l))
end PP

theorem up {M : FinSystem.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : Struct15 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), Struct15 c S Y ∧ Fintype.card n * FinSystem.dimOf Y = Fintype.card m * FinSystem.dimOf X := by
  classical
  have hX : (Sub.piProd fun _ : n => X).map (eqGtLeftMulMatrix b (eqGtEqOneZero b ι)) = X :=
    ((field31 b X).map (eqGtEqOneZero b ι)).eq174 (by rwa [← h.eq_field_one_map])
  have e : ((eqGtEqOneZero b ι).map φ).map (algebraMap E K') = (eqGtEqOneZero b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (field31 (K' := K') c X).map ((eqGtEqOneZero b ι).map φ)
  rw [e, ← h.eq_field_one_map] at hY
  exact ⟨_, hY, by rw [card_mul_dimOf_eq φ b c, hX]⟩
end Struct15

section Sec122
variable {M : LatticeSystem.{u} K}

theorem field_one_eq_field (A B : M.Sub ι) : field31 K' (A ⊓ B).1 = field31 K' A.1 ⊓ field31 K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem field_top_sub_one : field31 K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem field_bot_sub_one : field31 K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := Struct15.field31 (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.piProd_eq_gt_bot] at h
  exact h.eq257 (.bot_bot _)

theorem field_one_eq_field_one_field_one (A B : M.Sub ι) : field31 K' (A ⊔ B).1 = field31 K' A.1 ⊔ field31 K' B.1 := by
  have h := Struct15.field31 (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.piProd_eq_gt_eq] at h
  exact h.eq257 ((Struct15.field31 _ A).aux20 (.field31 _ B))

theorem field_map_one_eq (t : Matrix κ ι K) (A : M.Sub ι) :
    field31 K' (A.map t).1 = (field31 K' A.1).map (actOn _ (t.map (algebraMap K K'))) := by
  have h := (Struct15.field31 (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [eqGt_map_algebraMap_eq_blockDiagonal_eq_gt, piProd_map_blockDiagonal_eq_gt_eq_piProd] at h
  exact (Struct15.field31 _ _).eq257 h

theorem field_pullback_one_eq (t : Matrix κ ι K) (B : M.Sub κ) :
    field31 K' (B.pullback t).1 = (field31 K' B.1).comap (actOn _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [actOn_eq_sum_smul]
end Sec122

end CoreLib.NSExistsIntermediateField
