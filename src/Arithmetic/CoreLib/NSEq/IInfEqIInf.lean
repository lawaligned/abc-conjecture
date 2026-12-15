module

public import Arithmetic.CoreLib.NSEq.RelMapEndEqRel
public import Arithmetic.CoreLib.ModularVal.ZeroLeRel

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib.NSEq23
universe u
open LatticeSystem LatticeSystem.Sub

section LatticeSystemStrictFintypeSubRel
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_sub_bot_eq_card_mul : M.rel (⊤ : M.toLatticeSystem.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toLatticeSystem.Sub Unit) ⊥ := by
  rw [← rel_pow_eq_card_mul_rel, pow_top_sub_unit_eq_top, bot_sub_unit_pow]

theorem rel_top_sub_bot : M.rel (⊤ : M.toLatticeSystem.Sub ι) ⊥ ≠ ∞ := by
  rw [rel_top_sub_bot_eq_card_mul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne6 (A B : M.toLatticeSystem.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_sub_bot (aux254 _ le_top bot_le)

theorem iSup_rel_ne (A B : ℕ → M.toLatticeSystem.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_sub_bot (iSup_le fun _ => aux254 _ le_top bot_le)

abbrev fn115 (A : M.toLatticeSystem.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem eq_rel_toReal_add (A B : M.toLatticeSystem.Sub ι) : fn115 A = (M.rel A B).toReal + fn115 (A ⊓ B) := by
  rw [fn115, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.fintypeSubRelEqRel,
    ENNReal.toReal_add (rel_ne6 _ _) (rel_ne6 _ _)]

theorem eq_rel_toReal_add2 {A B : M.toLatticeSystem.Sub ι} (h : B ≤ A) : fn115 A = (M.rel A B).toReal + fn115 B := by
  rw [eq_rel_toReal_add A B, inf_eq_right.2 h]

theorem add_eq_add15 (A B : M.toLatticeSystem.Sub ι) : fn115 (A ⊔ B) + fn115 (A ⊓ B) = fn115 A + fn115 B := by
  rw [eq_rel_toReal_add2 (le_sup_right : B ≤ A ⊔ B), rel_eq_rel8, eq_rel_toReal_add A B, add_right_comm]

theorem strictMono_sub_imp : StrictMono (fn115 : M.toLatticeSystem.Sub ι → ℝ) := fun A B h => by
  rw [eq_rel_toReal_add2 h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rel_ne6 _ _)

theorem le_and_tendsto_eq4 (A : ℕ → M.toLatticeSystem.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => fn115 (A n)) atTop (𝓝 (fn115 B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (iSup_rel_ne _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (fn115 B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (eq_rel_toReal_add2 (M.strict (hB n)))

theorem le_and_tendsto_eq5 (A : ℕ → M.toLatticeSystem.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => fn115 (A n)) atTop (𝓝 (fn115 B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (iSup_rel_ne _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (fn115 B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (eq_rel_toReal_add2 (M.strict (hB n))).symm

@[reducible] def eqModularEqModularStrict : ModularVal (M.toLatticeSystem.Sub ι) where
  val := fn115
  modular := add_eq_add15
  strict := strictMono_sub_imp
  up A h _ := le_and_tendsto_eq4 A h
  down A h _ := le_and_tendsto_eq5 A h

theorem isLUB3 (s : Set (M.toLatticeSystem.Sub ι)) : ∃ B, IsLUB s B :=
  letI := eqModularEqModularStrict (M := M) (ι := ι)
  ModularVal.isLUB2 s

theorem isGLB_isGLB (s : Set (M.toLatticeSystem.Sub ι)) : ∃ B, IsGLB s B :=
  letI := eqModularEqModularStrict (M := M) (ι := ι)
  ModularVal.isGLB2 s

theorem eq_add9 {A K : M.toLatticeSystem.Sub ι} {A' : M.toLatticeSystem.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    fn115 A = fn115 A' + fn115 (A ⊓ K) := by rw [eq_rel_toReal_add A K, ← h]
end LatticeSystemStrictFintypeSubRel

theorem iSup_along_eq_gt_eq_piProd {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.along (fun k => t k i) (U i)).1 =
      ((Sub.piProd U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_along_one_iff_exists_eq.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, mem_piProd_one_iff_eq_gt.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [actOn_eq_sum_smul, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : actOn M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [actOn_eq_sum_smul, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (mem_along_one_iff_exists_eq.2 ⟨_, mem_piProd_one_iff_eq_gt.1 hx i, rfl⟩)

section Sec37
variable {L L' : Type*} [ValLattice L] [ValLattice L'] (f : BoundedLatticeHom L L') (fn94 : ∀ a, val (f a) = val a)
include fn94

theorem iSup_eq_iSup2 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (ModularVal.eq179 (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := ValLattice.iSup_lt_sup_add (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← fn94 (s.sup _), map_finset_sup] at hs
  rw [fn94]
  exact hs.le.trans (add_le_add (ModularVal.le79 (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem iInf_eq_iInf4 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine ModularVal.eq179 (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := ValLattice.inf_lt_iInf_add (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← fn94 (s.inf _), map_finset_inf] at hs
  rw [fn94]
  exact (ModularVal.le79 (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end Sec37

end CoreLib.NSEq23
