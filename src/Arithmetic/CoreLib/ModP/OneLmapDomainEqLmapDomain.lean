module

public import Arithmetic.CoreLib.ModP.GLfin

@[expose] public section

noncomputable section
namespace CoreLib.ModP.NSExistsVarPath
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem eq207 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : Vec p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem eq_zero25 (φ : Covec p) {n : ℕ} (h : n ∉ Set.range ι) : fn174 ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [fn174, LinearMap.comp_apply, this, map_zero]

theorem lmapDomain_eq_zero (h : Disjoint (Set.range ι) (Set.range ι')) (φ : Covec p) (v : Vec p) :
    fn174 ι φ (lmapDomainDefCovec ι' v) = 0 :=
  LinearMap.congr_fun (f := fn174 ι φ ∘ₗ lmapDomainDefCovec ι') (g := 0) (eq207 fun n => by
    rw [LinearMap.comp_apply, lmapDomain_eq]
    exact eq_zero25 φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem lmapDomain_ne_zero {v : Vec p} (h : v ≠ 0) : lmapDomainDefCovec ι v ≠ 0 := fun e => h (injective4 ι (e.trans (map_zero _).symm))

theorem one_lmapDomain_eq_lmapDomain {g : GLfin p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : Vec p) : g.1 (lmapDomainDefCovec ι v) = lmapDomainDefCovec ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ lmapDomainDefCovec ι) (g := lmapDomainDefCovec ι) (eq207 fun n => by simpa using h n) v

def MemOneEq (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : GLfin p →* GLfin p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (lmapDomainDefCovec (t l) v) = lmapDomainDefCovec (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev Pred24 (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem of_exists8 {t : L → ℕ ↪ ℕ} (ht : Pred24 t) (s : Finset L) : ∃ δ : GLfin p →* GLfin p, MemOneEq t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (lmapDomainDefCovec (t a) v) = lmapDomainDefCovec (t a) v := fun g => one_lmapDomain_eq_lmapDomain fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have eq23 : ∀ g, ∀ l ∈ s, ∀ v, (theoremGLfinOne p (t a) g).1 (lmapDomainDefCovec (t l) v) = lmapDomainDefCovec (t l) v := fun g l hl => one_lmapDomain_eq_lmapDomain fun n =>
      theoremG_one_eq _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (theoremGLfinOne p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (eq207 fun n => by
        change (theoremGLfinOne p (t a) g).1 ((δ h).1 _) = (δ h).1 ((theoremGLfinOne p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← lmapDomain_eq, new, theoremG_one_lmapDomain_eq, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← lmapDomain_eq, (hδ h).1 l hl, eq23 g l hl, eq23 g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, theoremG_one_eq _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => theoremGLfinOne p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (theoremGLfinOne p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, theoremG_one_lmapDomain_eq]
      · rw [(hδ g).1 l hl, eq23 g l hl]
    · change (theoremGLfinOne p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), theoremG_one_eq _ g (hn a (Finset.mem_insert_self a s))]

theorem MemOneEq.aux49 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : Pred24 t) {δ : GLfin p →* GLfin p} (h : MemOneEq t Finset.univ δ)
    (g : GLfin p) (l : L) (φ : Covec p) : aux49 (δ g) (fn174 (t l) φ) = fn174 (t l) (aux49 g φ) := eq207 fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change fn174 (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← lmapDomain_eq, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [lmapDomain_eq2, lmapDomain_eq2]; rfl
    · rw [lmapDomain_eq_zero (ht ne), lmapDomain_eq_zero (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, eq_zero25 _ fun h' => h₁ ⟨l, h'⟩,
      eq_zero25 _ fun h' => h₁ ⟨l, h'⟩]

end CoreLib.ModP.NSExistsVarPath
