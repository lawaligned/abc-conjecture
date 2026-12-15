module

public import Arithmetic.CoreLib.ModP.GLfin

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace CoreLib.ModP.Top
variable {p : ℕ} [Fact p.Prime]

abbrev Struct14 (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (Vec p)
abbrev fn215 (d : Vec p) : Struct14 p := span (ZMod p) {d}
abbrev coordOf (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : Struct14 p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : Struct14 p := coordOf p (Finset.range n)

theorem mem_coordOf_iff_not_mem {s : Finset ℕ} {v : Vec p} : v ∈ coordOf p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem mem_iff_ge_eq {n : ℕ} {v : Vec p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_coordOf_iff_not_mem]
theorem coordFn_eq (i : ℕ) (v : Vec p) : coordFn p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (coordOf p s) := by
  rw [coordOf, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem coordOf_empty_eq_bot : coordOf p ∅ = ⊥ := by simp [coordOf]
theorem coordOf_insert_eq_coordOf (i : ℕ) (s : Finset ℕ) : coordOf p (insert i s) = fn215 (e p i) ⊔ coordOf p s := by
  rw [coordOf, coordOf, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem mem_coordOf_iff_mem {i : ℕ} {s : Finset ℕ} : e p i ∈ coordOf p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => mem_coordOf_iff_not_mem.2 fun j hj => ?_⟩
  · simpa [e] using mem_coordOf_iff_not_mem.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem coordOf_ker_coordFn_eq (s : Finset ℕ) (i : ℕ) : coordOf p s ⊓ LinearMap.ker (coordFn p i) = coordOf p (s.erase i) := by
  ext v
  simp only [mem_inf, mem_coordOf_iff_not_mem, LinearMap.mem_ker, coordFn_eq, Finset.mem_erase]
  grind

theorem mem16 (v : Vec p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine mem_iff_ge_eq.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem le86 (B : Struct14 p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => mem16 v] with n hn using span_le.2 hn

theorem finrank_zMod_eq_finrank {B : Struct14 p} [FiniteDimensional (ZMod p) B] {d : Vec p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(fn215 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (fn215 d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem ker_eq {B : Struct14 p} {d : Vec p} {φ : Covec p} (hd : d ∈ B) (h : φ d ≠ 0) :
    fn215 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v fn94 => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem fn94 (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrank_zMod_eq_finrank_zMod_ker_add {B : Struct14 p} [FiniteDimensional (ZMod p) B] {d : Vec p} {φ : Covec p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrank_zMod_eq_finrank (d := d) fun h' => h (mem_inf.1 h').2, ker_eq hd h]
theorem not_mem {C : Struct14 p} {u v : Vec p} (hu : u ∉ C) (fn94 : v ∉ fn215 u ⊔ C) : u ∉ fn215 v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine fn94 (((fn215 u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem aux147 {P : Struct14 p → Prop} {C B : Struct14 p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (fn215 d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (Vec p), (t : Set (Vec p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (Vec p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem eq88 {B : Struct14 p} [FiniteDimensional (ZMod p) B] {d : Vec p} (hd : d ∉ B) :
    ∃ φ : Covec p, IsFinCovec p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((le86 B).and (mem16 d)).exists
  let φ : Covec p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v fn94 => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, fn94⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, fn94⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v fn94 => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB fn94), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem fn94), mul_zero]
theorem zero_eq7 {B : Struct14 p} [FiniteDimensional (ZMod p) B] {d : Vec p} (hd : d ∉ B) : ∃ g : GLfin p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (theoremAtSwapTheorem p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := eq88 hd
  obtain ⟨g, hg⟩ := GLfin.eq339 ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [le86 (B.map (g⁻¹).1.toLinearMap)] with n hn v fn94
  have field35 : v n = 0 := mem_iff_ge_eq.1 (hn fn94) n le_rfl
  have imp2 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := fn94
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem aux382 {u v : Vec p} (fn94 : v ≠ 0) (hu : u ∉ fn215 v) :
    ∃ g : GLfin p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' fn94).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := covec_isFinCovec_and_eq _ ind
  obtain ⟨g, hg⟩ := GLfin.eq339 _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def fn26 (B : Struct14 p) : Subgroup (GLfin p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem mem40 (g : GLfin p) : ∀ᶠ n in atTop, g ∈ fn26 (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (GLfin.aux_coordFn_eq_coordFn g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine mem_iff_ge_eq.trans (.trans (forall₂_congr fun i hi => ?_) mem_iff_ge_eq.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, coordFn_eq] at this
  rw [this]
theorem ker_map_one_toLinearMap {B : Struct14 p} {g : GLfin p} (hg : g ∈ fn26 B) (φ : Covec p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (aux49 g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem map_one_toLinearMap_eq {B : Struct14 p} {g : GLfin p} (hg : g ∈ fn26 B) : B.map g.1.toLinearMap = B := by
  simpa using ker_map_one_toLinearMap hg 0

end CoreLib.ModP.Top
