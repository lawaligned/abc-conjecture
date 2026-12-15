module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap

@[expose] public section

noncomputable section
namespace CoreLib.NSAux12
open LatticeSystem Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure SubImpSubmodule (M : LatticeSystem.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  fintypeSubEq : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  fintypeMatrixSubPullbackEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.pullback t) = (ψ B).comap (actOn F t)
  fintypeMatrixSub : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (actOn F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubImpSubmodule
variable {M : LatticeSystem.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubImpSubmodule M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le190 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.fintypeSubEq, inf_eq_left.2 h]

theorem top_sub_eq_top2 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.pullback_zero_matrix_eq (κ := ι) ⊥, P.fintypeMatrixSubPullbackEq, actOn_zero_matrix_eq, Submodule.comap_zero]

def botEq : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_bot_sub_iff {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.botEq := by
  rw [← Sub.bot_sub_unit_pow, Sub.pow_eq_eq,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.fintypeSubEq P.top_sub_eq_top2, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.fintypeMatrixSubPullbackEq, Submodule.mem_comap, actOn_selMat_eq_comp]
  rfl

abbrev W : Type u := F ⧸ P.botEq

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.botEq.mkQ.compLeft α

theorem surjective4 (α : Type) : Surjective (P.q α) := fun w => by
  choose v fn94 using fun i => P.botEq.mkQ_surjective (w i)
  exact ⟨v, funext fn94⟩

theorem ker_eq_bot_sub : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [mem_bot_sub_iff, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem actOn_eq_actOn (t : Matrix κ ι R) (v : ι → F) : P.q κ (actOn F t v) = actOn P.W t (P.q ι v) := by
  funext k
  change P.botEq.mkQ (actOn F t v k) = _
  simp only [actOn_eq_sum_smul, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_eq2 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_eq_bot_sub, sup_eq_left.2 (P.le190 bot_le)]

theorem mem_iff_mem {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_eq2, Submodule.mem_comap]

theorem le_iff_le4 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_eq2]

theorem bot_sub_eq_bot2 : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← ker_eq_bot_sub, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem top_sub_eq_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, top_sub_eq_top2, Submodule.map_top, LinearMap.range_eq_top.2 (P.surjective4 ι)]

theorem eq328 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjective4 ι w
  simp only [Submodule.mem_inf, mem_iff_mem, P.fintypeSubEq]

theorem pullback_eq_comap_actOn (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.pullback t) = (P.φ B).comap (actOn P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjective4 ι w
  simp only [Submodule.mem_comap, ← actOn_eq_actOn, mem_iff_mem, P.fintypeMatrixSubPullbackEq]

theorem map_eq_map_actOn (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (actOn P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, fn94, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.fintypeMatrixSub t A fn94)
    rw [← ker_eq_bot_sub, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.mem_iff_mem.2 ha, by rw [map_add, hz, add_zero, actOn_eq_actOn]⟩
  · rw [Submodule.map_le_iff_le_comap, ← pullback_eq_comap_actOn, le_iff_le4]
    exact P.le190 (Sub.map_le_iff_le_pullback.1 le_rfl)

theorem _root_.CoreLib.NSAux12.eq_oplus_map_actOn {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (oplus A B).map (actOn W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, mem_oplus_iff_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem eq434 (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.oplus B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (eq_oplus_map_actOn A.1 B.1)
  rw [e, map_eq_map_actOn, Sub.oplus_eq_pullback_selMat, eq328, pullback_eq_comap_actOn, pullback_eq_comap_actOn, eq_oplus_map_actOn, actOn_selMat_eq_funLeft, actOn_selMat_eq_funLeft, oplus]

theorem botMem : Bot_memFintypeBot R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.bot_sub_eq_bot2⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.eq328 A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.eq434 A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.map_eq_map_actOn t A⟩
  fintypeMatrixMemImpComap := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.pullback t, P.pullback_eq_comap_actOn t B⟩

def eqEq22 : LatticeSystem.{u} R := LatticeSystem.ofData P.W _ P.botMem

def hom : M.Hom P.eqEq22 where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.eq434 A B)
      map_inf' A B := Subtype.ext (P.eq328 A B)
      map_top' := Subtype.ext P.top_sub_eq_top
      map_bot' := Subtype.ext P.bot_sub_eq_bot2 }
  fintypeMatrix2 t A := Subtype.ext (P.map_eq_map_actOn t A)
  fintypeMatrix3 t B := Subtype.ext (P.pullback_eq_comap_actOn t B)

theorem surjective_app : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem app_le_app_iff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.le_iff_le4

end SubImpSubmodule
end CoreLib.NSAux12
