module

public import Arithmetic.CoreLib.ProjLine.MapEqAddLe
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSDegNatDegree
open LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iInf_one_iff_mem_one {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_inf_one_iff.trans (by simp)

theorem map_iSup_sub_eq_iSup_map_sub {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    LatticeSystem.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (galoisConnection_map_eq_pullback t)

theorem eq228 {A B : M.Sub ι} (h : A ≤ B) (h' : dimOf B ≤ dimOf A) : A = B :=
  ModularVal.eq179 (L := M.Sub ι) h h'

theorem map_add_le_map (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_one_iff_exists_mem_one_exists.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (actOn_add_eq_actOn_add_actOn s t x).symm⟩

theorem map_sum_mem_le {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (map_add_le_map _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem dimOf_eq_map_eq_dimOf {t : Matrix κ ι K} (ht : pullback t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    dimOf (M := M) (A.map t) = dimOf A := by
  rw [dimOf_eq_dimOf_map t A, ht, inf_bot_eq, dimOf_bot_sub_eq, add_zero]

theorem pullback_bot_sub_eq_bot [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : pullback t (⊥ : M.Sub ι) = ⊥ :=
  pullback_bot_sub_eq2 (Matrix.nonsing_inv_mul t ht.isUnit)

theorem map_pullback_eq [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).pullback t = A := by
  rw [map_pullback_eq2, pullback_bot_sub_eq_bot ht, sup_bot_eq]

theorem pullback_eq_map_inv [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.pullback t = A.map t⁻¹ :=
  (map_eq_pullback (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem pullback_map_eq2 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.pullback t).map t = A := by
  rw [pullback_eq_map_inv ht, map_eq_map_mul, Matrix.mul_nonsing_inv t ht.isUnit, LatticeSystem.Sub.map_one_matrix_eq]

theorem dimOf_eq_dimOf_eq_map_add_dimOf {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : pullback t (⊥ : M.Sub κ) = ⊥) (tendstoAtTop : pullback J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    dimOf B = dimOf (M := M) (B.map J) + dimOf (M := M) (B.pullback t) := by
  rw [dimOf_eq_dimOf_map J B, tendstoAtTop, inf_comm, ← pullback_map_eq, dimOf_eq_map_eq_dimOf ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def iInfPullbackSelMat (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).pullback (selMat K (f j))

theorem mem_iInf_one_iff_comp_mem_one {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (iInfPullbackSelMat f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [iInfPullbackSelMat, mem_iInf_one_iff_mem_one, mem_pullback_selMat_one]

theorem iInf_eq_iInf_eq (A B : ∀ j, M.Sub (τ j)) :
    iInfPullbackSelMat f A ⊓ iInfPullbackSelMat f B = iInfPullbackSelMat f fun j => A j ⊓ B j :=
  eq213 fun x => by simp only [mem_one_iff_mem_one_and_mem, mem_iInf_one_iff_comp_mem_one, forall_and]

theorem map_le_iInf {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ iInfPullbackSelMat f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_iInf_one_iff_comp_mem_one f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem actOn_eq_sum_actOn (t : Matrix κ ι K) (x : ι → M.W) :
    actOn M.W t x = ∑ j, actOn M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, actOn_eq_sum_smul, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem iInf_map_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (iInfPullbackSelMat f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actOn_eq_sum_actOn hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (mem_iInf_one_iff_comp_mem_one f).1 hx j, rfl⟩

open Classical in
private theorem dimOf_iInf_eq_gt (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    dimOf (iInfPullbackSelMat f fun i => if i ∈ insert j s then A i else ⊥) =
      dimOf (A j) + dimOf (iInfPullbackSelMat f fun i => if i ∈ s then A i else ⊥) := by
  rw [dimOf_eq_dimOf_map (selMat K (f j))]
  congr 2
  · refine le_antisymm (map_le_iff_le_pullback.2 fun x hx => mem_pullback_selMat_one.2 ?_) fun y hy => ?_
    · simpa using (mem_iInf_one_iff_comp_mem_one f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine mem_map_selMat_one.2 ⟨x, (mem_iInf_one_iff_comp_mem_one f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine eq213 fun x => ?_
    simp only [mem_one_iff_mem_one_and_mem, mem_iInf_one_iff_comp_mem_one, mem_pullback_selMat_one]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem dimOf_iInf_eq_sum (A : ∀ j, M.Sub (τ j)) : dimOf (iInfPullbackSelMat f A) = ∑ j, dimOf (A j) := by
  classical
  have h : ∀ s : Finset J, dimOf (iInfPullbackSelMat f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, dimOf (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (iInfPullbackSelMat f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (mem_bot_sub_one_iff_eq_zero.1 ((mem_iInf_one_iff_comp_mem_one f).1 hx p.1)) p.2
      simp [this, dimOf_bot_sub_eq]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert dimOf_iInf_eq_gt hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
  (hφ : ∀ A : M.Sub Unit, dimOf (M := N) (φ.app Unit A) = dimOf A)
include hφ

theorem dimOf_eq_app_eq_dimOf (A : M.Sub ι) : dimOf (M := N) (φ.app ι A) = dimOf A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → dimOf (M := N) (φ.app ι A) = dimOf A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.appBotEqBot, dimOf_bot_sub_eq, dimOf_bot_sub_eq]
    | insert j s _ ih =>
      intro A hA
      rw [dimOf_eq_dimOf_map (selMat K fun _ : Unit => j) A, dimOf_eq_dimOf_map (selMat K fun _ : Unit => j) (φ.app ι A), ← φ.fintypeMatrix2, hφ,
        ← ih (A ⊓ _), φ.app_eq_app, φ.fintypeMatrix3, φ.appBotEqBot]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_selMat_one.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem app_iSup_eq_iSup_app {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := ValLattice.iSup_eq_iSup4 (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [eq_dimOf, dimOf_eq_app_eq_dimOf φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end NSDegNatDegree
end ProjLine
end CoreLib
