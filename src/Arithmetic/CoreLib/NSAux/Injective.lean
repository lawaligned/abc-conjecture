module

public import Arithmetic.CoreLib.NSAux.SingleOneTheorem

@[expose] public section

noncomputable section
namespace CoreLib.NSAux12
open LatticeSystem Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive VarT (M : LatticeSystem.{u} R) : Type u
  | fn168 (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → VarT M) (j : Fin m) : VarT M

structure Struct17 (M : LatticeSystem.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → VarT M

variable {M : LatticeSystem.{u} R}

def VarT.depth : VarT M → ℕ
  | .fn168 _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def VarT.absEqGtNamespaceStruct : VarT M → Struct17 M
  | .fn168 n m T x _ => ⟨n, m, T, x⟩

namespace Struct17
variable (g : Struct17 M)

def fn168 (j : Fin g.m) : VarT M := .fn168 g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def linForm : Submodule R (VarT M → M.W) := pull (Sum.elim g.x g.fn168) g.T

def pre : Submodule R (VarT M → M.W) := pull g.x (g.T.map (selMat R Sum.inl))

@[simp] theorem absEq_eq (j : Fin g.m) : (g.fn168 j).absEqGtNamespaceStruct = g := rfl

theorem injective7 : Injective g.fn168 := fun _ _ h => by simpa [fn168] using h

theorem depth_lt_depth (i : Fin g.n) : (g.x i).absEqGtNamespaceStruct.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).absEqGtNamespaceStruct.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def fn152 : Set (VarT M) := {a | a.absEqGtNamespaceStruct ≠ g}

variable {g} {h : Struct17 M}

theorem range_subset (hd : h.depth ≤ g.depth) : range h.x ⊆ g.fn152 := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.depth_lt_depth i) (not_lt.2 hd)

theorem supported_linForm (hd : h.depth ≤ g.depth) (h6 : h ≠ g) : Supported M g.fn152 h.linForm :=
  supported_pull (by rw [Sum.range_eq]; exact union_subset (range_subset hd) (range_subset_iff.2 fun _ => h6)) _

end Struct17

variable (c : M.Struct)

def conj (G : Finset (Struct17 M)) : Submodule R (VarT M → M.W) := G.inf Struct17.linForm

theorem conj_le_conj {G H : Finset (Struct17 M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def And3 (G : Finset (Struct17 M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (Struct17 M)} {A B : Submodule R (VarT M → M.W)}

theorem And3.union2 [DecidableEq (Struct17 M)] (hG : And3 c G) (hH : And3 c H) : And3 c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).aux101 (conj_le_conj (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).aux101 (conj_le_conj (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem And3.insert2 [DecidableEq (Struct17 M)] (hG : And3 c G) {g : Struct17 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : And3 c (insert g G) := by
  intro h hh
  refine Le.aux101 ?_ (conj_le_conj (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem And3.and5 (hG : And3 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : And3 c H := by
  refine fun h hh => (hG h (hHG hh)).aux101 (conj_le_conj fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem And3.conj_erase [DecidableEq (Struct17 M)] (hG : And3 c G) {g : Struct17 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : Supported M g.fn152 A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : Supported M g.fn152 (conj (G.erase g)) := supported_inf _ fun h hh =>
    Struct17.supported_linForm (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.linForm := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).aux101 <| conj_le_conj fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (Struct17.range_subset le_rfl) g.injective7 (fun j h => h rfl) (e ▸ h)
  exact (hC.aux253.aux41 hpre).trans key

theorem And3.conj2 (hG : And3 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → Supported M g.fn152 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | h6
    · exact h.aux101 (conj_le_conj (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image Struct17.depth h6
      obtain ⟨hg, h8⟩ := Finset.mem_sdiff.1 hg
      have h9 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases h10 : k ∈ H
        · exact hd g hg h8 k h10
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, h10⟩)
      have hsub := Finset.erase_subset g G
      have a4 : And3 c (G.erase g) := hG.and5 hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun h6 => hn (Finset.mem_erase.2 ⟨h6, hk⟩)
        exact h9 l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) a4 (Finset.subset_erase.2 ⟨hHG, h8⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.conj_erase hg h9 (hA g hg h8) h)

def Pred57 (c : M.Struct) (A : Submodule R (VarT M → M.W)) : Prop := ∃ G, And3 c G ∧ Le c (conj G) A

theorem pred_top2 : Pred57 c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), top2⟩

theorem Pred57.pred47 (h : Pred57 c A) (hAB : Le c A B) : Pred57 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem Pred57.mono (h : Pred57 c A) (hAB : A ≤ B) : Pred57 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.aux168 hAB⟩

theorem Pred57.aux41 (hA : Pred57 c A) (hB : Pred57 c B) : Pred57 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.union2 hH, (hA.aux101 (conj_le_conj Finset.subset_union_left)).aux41
    (hB.aux101 (conj_le_conj Finset.subset_union_right))⟩

theorem conj_linForm {g : Struct17 M} (hg : g ∈ G) : Le c (conj G) g.linForm :=
  (supported_pull (subset_univ _) g.T).aux253.aux101 (Finset.inf_le hg)

theorem Pred57.linForm {g : Struct17 M} (h : Pred57 c g.pre) : Pred57 c g.linForm := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insert2 (hG.conj2 (Finset.filter_subset _ _) ?_ ?_ h),
    conj_linForm (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have h8 : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 h8)
  · intro k hk hn
    exact supported_pull (Struct17.range_subset (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem Pred57.aux218 {g : Struct17 M} (hg : g.n = 0) (hA : Supported M (range g.fn168) A) (h : Pred57 c A) : Le c g.linForm A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [Struct17.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [Struct17.pre, mem_pull_one_iff, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : And3 c (insert g G) := hG.insert2 (hpre ▸ top2)
  have key := hG'.conj2 (H := {g}) (by simp) (by simp [hd]) ?_ (h.aux101 (conj_le_conj (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end CoreLib.NSAux12
