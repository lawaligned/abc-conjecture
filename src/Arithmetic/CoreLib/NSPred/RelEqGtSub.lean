module

public import Arithmetic.CoreLib.NSPred.EqZeroTrans

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSPred12
open LatticeSystem LatticeSystem.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem eq_gt_one_eq_pow [DecidableEq ρ] (V : M.Sub Unit) : fn46 (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_along_one_iff_exists_eq.1 hx
    exact mem_one_iff_eq_gt_mem.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => along (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine mem_along_one_iff_exists_eq.2 ⟨x i, mem_one_iff_eq_gt_mem.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem fromCols_one_matrix_elim [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    fn46 (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = fn46 v U ⊔ V.pow ρ := by
  rw [← eq_gt_one_eq_pow, fn46, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem app_eq_gt_app {N : LatticeSystem.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (fn46 v U) = fn46 v fun i => ψ.app Unit (U i) := by
  simp only [fn46, map_finset_sup, Function.comp_def, ψ.app_along_eq_app]

variable {I : Type} {N : I → LatticeSystem.{u} R}

private theorem eq_iInf {A : (piProd N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (piProd N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (iInfOneComap S) = S p) → π.app ρ A = S p) :
    A = iInfOneComap S := by
  obtain ⟨S', rfl⟩ := bijective_iInf_sub_imp.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := app_iInf_eq (N := N) p
  rw [← h p π hπ, hπ]

theorem eq_gt_iInf_eq (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    fn46 v (fun i => iInfOneComap fun p => U p i) = iInfOneComap fun p => fn46 v (U p) :=
  eq_iInf fun p π hπ => by simp only [app_eq_gt_app, hπ]

theorem iInf_pow_eq_iInf (V : ∀ p, (N p).Sub Unit) : (iInfOneComap V).pow ρ = iInfOneComap fun p => (V p).pow ρ :=
  eq_iInf fun p π hπ => by simp only [π.app_pow_eq_app, hπ]
end Span

variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T)

theorem eq_eq_of_exists (𝓛 : Finset T) (n : ℝ) : ∃ (M : FinSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, Pred2 𝓛 (l i)) →
      FinSystem.dimOf (M := M) (fn46 v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (eqZeroTrans τ 𝓛 n).fintype_and_fintype
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l h6 hl => ?_⟩
  rw [← eq_gt_eq2 τ 𝓛 n h6 hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [FinSystem.iSup_one_eq_iSup, fn46, sup_one_eq_sup, Finset.sup_univ_eq_iSup]

theorem rel_eq_gt_sub (𝓛 : Finset T) (n : ℝ) : ∃ (M : FinSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (fn46 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := eq_eq_of_exists τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have field147 : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      FinSystem.dimOf (M := M) (fn46 v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← fromCols_one_matrix_elim, ← τ.aux64 φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := field147 (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [fn46, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.eq_zero2, zero_add] at empty
  rw [FinSystem.rel_eq_ofReal_rel, ModularVal.rel_eq_sub, FinSystem.eq_dimOf, FinSystem.eq_dimOf, empty]
  exact congrArg _ (sub_eq_of_eq_add (field147 v l hl))

end CoreLib.NSPred12
