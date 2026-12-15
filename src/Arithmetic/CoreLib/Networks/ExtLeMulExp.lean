module

public import Arithmetic.CoreLib.Networks.ExtRecEqEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqImpEq
open Flat (halfPerimeter)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : Network}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem EqSumEq.ext_le_mul_exp [Nonempty M] (ha : EqSumEq a μ φ) (fn225 : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → Plane) (hk : ∀ u, EqImpEq2 a φ (y₀ u) fn225) (q : Q → Plane) (hG : 0 < G) :
    (ext a μ φ fn225 q).ex F G ≤
      a.ex F G * Real.exp ((halfPerimeter (Sum.elim y₀ q) - halfPerimeter y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ fn225 y₀
  have h₁ : EqSumEq a₁ μ (recEqGtTheoremImp a μ φ fn225 y₀) := eqSum_ext_recEq fn225 y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.aux23 ha ?_ fun s => (ext_recEq_eq fn225 y₀ s).le).le257 F hG
    rintro (v | u)
    exacts [eqImp_eq_gt v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v fn94 => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 fn94
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have n2 : a₁.NeZeroImpMemEq T c := fun x hx u hu v fn94 => by
    obtain ⟨s, rfl⟩ := h₁.eq217 hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v fn94
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, fn94⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v fn94
    exact ⟨u, rfl⟩
  have h6 := Network.le_mul_exp_halfPerimeter F a₁ T c n2 (hmem u₀) q hG
  rw [halfPerimeter_eq_halfPerimeter _ y₀ hrange, halfPerimeter_eq_halfPerimeter _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at h6
  have x2 : (ext a μ φ fn225 q).Eq16 (a₁.eq60 (.inr u₀) (c (.inr u₀)) q) := by
    refine (eqSum_ext_recEq fn225 q).aux23 (h₁.eq60 _ _ q) ?_ fun s =>
      ((ext_recEq_eq fn225 q s).trans ((eq395 _ _ q s).trans (ext_recEq_eq fn225 y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (x2.le257 F hG).trans (h6.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem eq_of_exists {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem EqSumEq.mul_exp_halfPerimeter_elim [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : EqSumEq a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : EqImpEq2 a φ (a.y v₀) Prod.snd) (q : Q → Plane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfPerimeter (Sum.elim a.y q) - halfPerimeter a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.eq_zero75, zero_mul]
    exact Network.zero_le14 F G _
  let y₀ : Unit → Plane := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := recEqGtTheoremImp a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : EqSumEq a₁ (fun s => μ s.1) φ₁ := eqSum_ext_recEq _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.aux23 h₁ (fun v => (eqImp_eq_gt v).ext _ _) fun s => (ext_recEq_eq _ y₀ s).ge).le257 F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ h6 using fun v => eq_of_exists (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [h6 v g x (not_exists.1 hx)]
  have hC := Network.mul_exp_halfPerimeter_elim_sub_halfPerimeter F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [halfPerimeter_eq_halfPerimeter a₁.y a.y hrange, halfPerimeter_eq_halfPerimeter (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have x2 : (a₁.eq60 (.inr ()) (fun m : M => m) q).Eq16 (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.eq60 _ _ q).aux23 (eqSum_ext_recEq _ q) ?_ fun s =>
      (((eq395 _ _ q s).trans (ext_recEq_eq _ y₀ s)).trans (ext_recEq_eq _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(eqImp_eq_gt v).ext _ _, hk.ext _ _, eqImp_ext_recEq _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (x2.le257 F hG))

end action
end CoreLib.Networks.NSEqImpEq
