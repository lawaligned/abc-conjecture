module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap

@[expose] public section

noncomputable section
namespace CoreLib.NSAux12
open LatticeSystem Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem injective_and_range_eq {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem eq_eq3 {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem and10 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := injective_and_range_eq ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := eq_eq3 (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := eq_eq3 (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem pullback_selMat_map_selMat {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.pullback (selMat R f)).map (selMat R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selMat_one.1 h
    exact Sub.mem_pullback_selMat_one.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.mem_map_selMat_one.2 ⟨_, Sub.mem_pullback_selMat_one.2 (e.symm ▸ h), e⟩

theorem pullback_selMat_map_selMat_inl_eq_map (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.pullback (selMat R (Sum.map f id))).map (selMat R Sum.inl) = (T.map (selMat R Sum.inl)).pullback (selMat R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selMat_one.1 h
    exact Sub.mem_pullback_selMat_one.2 (Sub.mem_map_selMat_one.2 ⟨_, Sub.mem_pullback_selMat_one.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.mem_map_selMat_one.1 (Sub.mem_pullback_selMat_one.1 h)
    refine Sub.mem_map_selMat_one.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.mem_pullback_selMat_one.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem aux92 (c : M.Struct) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull_one_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_comp_eq_pull (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.pullback (selMat R f)) :=
  Submodule.ext fun _ => by rw [mem_pull_one_iff, mem_pull_one_iff, Sub.mem_pullback_selMat_one]; rfl

theorem pull_eq_pull (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem le149 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := mem_pull_one_iff.1 (h (mem_pull_one_iff.2 (e.symm ▸ hy)))
  rwa [e] at this

def Supported (M : LatticeSystem.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem supported_pull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : Supported M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem Supported.mono {s t : Set X} {A} (h : Supported M s A) (hst : s ⊆ t) : Supported M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact supported_pull (hx.trans hst) S

theorem supported_top (s : Set X) : Supported M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem Supported.aux41 {s : Set X} {A B} (hA : Supported M s A) (hB : Supported M s B) : Supported M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.oplus T, by simp [hx, hy], rfl⟩

theorem supported_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, Supported M s (A j)) : Supported M s (G.inf A) :=
  Finset.inf_induction (supported_top s) (fun _ a _ b => a.aux41 b) h

def Le (c : M.Struct) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.Struct} {A B C : Submodule R (X → M.W)}

theorem pull2 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.aux101 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.aux168 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem Supported.aux253 {s : Set X} (h : Supported M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact pull2 x (c.of_le le_rfl)

theorem top2 : Le c A ⊤ := (supported_top univ).aux253.aux101 le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := and10 x y
  simp only [pull_comp_eq_pull] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (le149 hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.aux41 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := and10 x y
  simp only [pull_comp_eq_pull] at h₁ h₃ h₁' h₃'
  exact ((pull2 w (aux92 c (c.comap _ h₂) (c.comap _ h₂'))).aux101 (le_inf h₁ h₁')).aux168
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := and10 z y
  simp only [pull_comp_eq_pull] at h₁ h₃
  have h := c.trans (c.of_le (le149 hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (le149 hw h₃)))
  simpa only [pullback_selMat_map_selMat hz.of_comp] using c.map (selMat R f) h

theorem Le.elim {s : Set X} (hC : Supported M s C) (hA : Supported M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (h6 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selMat R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := injective_and_range_eq (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := eq_eq3 (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := eq_eq3 (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := eq_eq3 (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => h6 j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.pullback (selMat R Sum.inl)) := fun S =>
    pull_comp_eq_pull (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_comp_eq_pull] at h ⊢
  rw [e₁, e₁, ← pull_eq_pull] at h
  have h' := c.map (selMat R Sum.inl) (h.congr hwy)
  rw [pullback_selMat_map_selMat Sum.inl_injective, inf_comm, Sub.pullback_map_eq_map, pullback_selMat_map_selMat_inl_eq_map, inf_comm] at h'
  exact pull2 w h'

def ev (M : LatticeSystem.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem eq199 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def singleOneTheorem (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem singleOne_eq_comp {α : Type} (x : α → X) (ω : X → M.W) : ev M (singleOneTheorem R x) ω = ω ∘ x := by
  funext i; simp [eq199, singleOneTheorem]

theorem actOn_imp_eq_actOn (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (actOn (X →₀ R) t v) ω = actOn M.W t (ev M v ω) := by
  funext k; simp [eq199, actOn_eq_sum_smul]

theorem add_eq_add10 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [eq199]

theorem eq241 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [eq199]

theorem smul_eq_smul5 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [eq199]

theorem zero_eq5 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [eq199]

theorem aux150 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = actOn (X →₀ R) V (singleOneTheorem R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := injective_and_range_eq (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [actOn_eq_sum_smul, singleOneTheorem, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def aux36 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_aux_one_iff {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ aux36 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem aux_singleOne_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : aux36 (singleOneTheorem R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_aux_one_iff, singleOne_eq_comp, mem_pull_one_iff]

theorem aux_actOn_imp_eq (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    aux36 (actOn (X →₀ R) t v) S = aux36 v (S.pullback t) :=
  Submodule.ext fun ω => by rw [mem_aux_one_iff, actOn_imp_eq_actOn, mem_aux_one_iff, Sub.mem_pullback_one_iff_actOn_mem_one]

theorem aux436 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (aux36 v S) (aux36 v T) := by
  obtain ⟨n, x, V, rfl⟩ := aux150 v
  rw [aux_actOn_imp_eq, aux_actOn_imp_eq, aux_singleOne_eq_pull, aux_singleOne_eq_pull]
  exact pull2 x (c.comap V h)

end CoreLib.NSAux12
