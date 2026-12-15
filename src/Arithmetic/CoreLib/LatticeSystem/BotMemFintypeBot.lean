module

public import Arithmetic.CoreLib.ActOnFromColsEqActOn

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure LatticeSystem (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [arg44 : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (actOn W t) ∈ D κ
  fintypeMatrixMemImpComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (actOn W t) ∈ D ι
attribute [instance] LatticeSystem.arg44 LatticeSystem.mod

namespace LatticeSystem
variable {R : Type} [CommRing R] (M : LatticeSystem.{u} R)
theorem aux410 (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.fintypeMatrixMemImpComap (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [actOn, funext_iff]
theorem oplus_mem {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    oplus A B ∈ M.D (ι ⊕ κ) := by
  simpa [oplus] using M.inf_mem (M.fintypeMatrixMemImpComap (selMat R Sum.inl) hA) (M.fintypeMatrixMemImpComap (selMat R Sum.inr) hB)
theorem iInf_mem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.aux410 ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.aux410 ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (actOn M.W t), M.map_mem t A.2⟩
def Sub.pullback (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (actOn M.W t), M.fintypeMatrixMemImpComap t B.2⟩
def Sub.oplus (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨CoreLib.oplus A.1 B.1, M.oplus_mem A.2 B.2⟩
theorem mem42 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem fun j => by simpa using M.fintypeMatrixMemImpComap (selMat R fun i => (i, j)) (A j).2
def Sub.piProd {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), mem42 A⟩
theorem pow_mem_pow2 (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem fun i => by
    have h := M.fintypeMatrixMemImpComap (selMat R fun _ : Unit => i) U.2
    rw [actOn_selMat_eq_funLeft] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), pow_mem_pow2 ι U⟩
def Sub.along (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : LatticeSystem.{u} R) (N : LatticeSystem.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  fintypeMatrix2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  fintypeMatrix3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.pullback t) = (app κ B).pullback t
structure Struct (M : LatticeSystem.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι}, le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.pullback t) (B.pullback t)
end LatticeSystem
namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R}
inductive Struct70 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → Struct70 𝒰 Unit U
  | bot (ι) [Fintype ι] : Struct70 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : Struct70 𝒰 ι A → Struct70 𝒰 ι B → Struct70 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : Struct70 𝒰 ι A → Struct70 𝒰 ι B → Struct70 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : Struct70 𝒰 ι A → Struct70 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : Struct70 𝒰 κ B → Struct70 𝒰 ι (B.pullback t)
end LatticeSystem
structure LatticeSystem.SysAction {R : Type} [CommRing R] (G : Type) [Group G] (M : LatticeSystem.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure Bot_memFintypeBot (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (actOn W t) ∈ D κ
  fintypeMatrixMemImpComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (actOn W t) ∈ D ι
@[reducible] def LatticeSystem.ofData {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : Bot_memFintypeBot R W D) : LatticeSystem.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  fintypeMatrixMemImpComap := h.fintypeMatrixMemImpComap

end CoreLib
