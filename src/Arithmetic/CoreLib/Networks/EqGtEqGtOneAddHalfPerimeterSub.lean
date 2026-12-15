module

public import Arithmetic.CoreLib.Networks.ExistsSmulOmit

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem and_and [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : ImpSmulDef Γ σ) (hσ' : ImpSmulDef Γ σ') (ht : ExistsSmulOmit Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ fn190 ρ + fn190 σ' ≤ fn190 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.aux21 g a) = hσ'.aux21 g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have h6 : ∀ b : Quotient σ', ∃ g, hσ'.aux21 g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using h6
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.aux21 (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.aux21 (g p.1)⁻¹ p.2
  have h8 : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← h8 p, hp, h8]
    refine Prod.ext h1 (Subtype.ext ((hσ.aux21 (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [fn190, fn190, fn190, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem top_setoid_eq_zero [Nonempty Ω] : fn190 (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [fn190, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem eq_gt_one_add (y : V → Plane) (k : A → Plane) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    fn269 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = fn269 y D + fn269 k M := by
  rw [fn269, fn269, fn269, ← mul_add_eq_mul4 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def eq9 (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → Plane) (k : A ⊕ C → Plane) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem halfPerimeter_comp_inl_le : halfPerimeter (k ∘ .inl) ≤ halfPerimeter k :=
  halfPerimeter_le_halfPerimeter _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem eqGt_eq_gt_one_add_halfPerimeter_sub [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : ImpSmulDef Γ (s u))
    (hσ' : ImpSmulDef Γ σ') (ht : ExistsSmulOmit Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    eqGtDefImpSetoid G w (fun p => y p.1 + k p.2) (eq9 s B (s u)) + (halfPerimeter k - halfPerimeter (k ∘ .inl)) * fn190 σ' ≤
      eqGtDefImpSetoid G w (fun p => y p.1 + k p.2) (eq9 s B σ') + (halfPerimeter k - halfPerimeter (k ∘ .inl)) * fn190 (s u) := by
  classical
  obtain ⟨ρ, hρ, h6, x2⟩ := and_and hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let eq23 : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have eqEq21 : eq23.Nonempty := univ_nonempty.map
  have tell := eqGt_le_eqGt_add_union_sub_mul G w (fun p => y p.1 + k p.2) (κ := eq9 s B σ') (σ := ρ) (hD.product eqEq21)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : fn269 k eq23 = halfPerimeter (k ∘ .inl) := by
      rw [halfPerimeter_eq_mul_range2, fn269, Set.range_comp]
      simp [eq23]
    have h8 : fn269 k univ = halfPerimeter k := by rw [halfPerimeter_eq_mul_range2, fn269, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), eq_gt_one_add y k hD eqEq21,
      eq_gt_one_add y k hD (eqEq21.mono (subset_univ _)), hvol, h8] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have aux15 := eqGt_le_eqGt5 G w (fun p => y p.1 + k p.2) (κ := fn137 (eq9 s B σ') (D ×ˢ univ) ρ)
      (κ' := eq9 s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left x2 (sub_nonneg.2 (halfPerimeter_comp_inl_le k))]
    rintro ⟨v, a | c⟩
    · exact le117 ..
    by_cases fn94 : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [eq197 _ _ (by simp [D, fn94, hvu])]
        simp only [eq9, fn94, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact h6
      · refine (le117 ..).trans ?_
        simp only [eq9, fn94, ite_true, sup_eq_left.2 ((hnext v fn94).resolve_left hvu)]
        exact le_sup_left
    · simp [eq9, fn94]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem eqGt_eq_gt_one_add_le_eqGt [Nonempty Ω] [Nonempty A] (hs : ∀ v, ImpSmulDef Γ (s v)) (ht : ∀ v ∈ B, ExistsSmulOmit Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    eqGtDefImpSetoid G w (fun p => y p.1 + k p.2) (eq9 s B (s u)) ≤
      eqGtDefImpSetoid G w (fun p => y p.1 + k p.2) (eq9 s B ⊤) + (halfPerimeter k - halfPerimeter (k ∘ .inl)) * fn190 (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | x2
  · have step := eqGt_eq_gt_one_add_halfPerimeter_sub G w y k hu (hs u) impSmul_top_setoid ((ht u hu).mono le_top) le_top
      fun v fn94 => .inl (by simpa using filter_eq_empty_iff.1 h0 fn94)
    rwa [top_setoid_eq_zero, mul_zero, add_zero] at step
  · obtain ⟨u', hu', x3⟩ := exists_min_image _ ξ x2
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := eqGt_eq_gt_one_add_halfPerimeter_sub G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v fn94 =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v fn94 (x3 v (mem_filter.2 ⟨fn94, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end CoreLib.Networks.NSFn3
