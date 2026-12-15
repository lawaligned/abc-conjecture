module

public import Arithmetic.CoreLib.RFiltration.Joint
public import Arithmetic.CoreLib.RFiltration.AuxStepEqISup
public import Arithmetic.CoreLib.RFiltration.FilterEqGt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSFilterEqGt
variable {L : Type*} [ValLattice L]

theorem integralIoi_eq_integral_filterEq {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : RFiltration L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integralIoiZeroStepAdd deg z = ∫ a, filterEqGt (fun D => deg (F D)) f a := by
  have e : filterEqGt (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [filterEqGt, step, top]
  have int := integrable_filterEq (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_ioi_zero_add int

section Pred59
variable {x y : RFiltration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def eq5 (x y : RFiltration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem step_one_step_le {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ eq5 x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem union_eq2 (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    eq5 x y β γ (D ∪ E) = eq5 x y β γ D ⊔ eq5 x y β γ E := Finset.sup_union

theorem inter_eq2 (hx : Zero4 x β) (hy : Zero4 y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    eq5 x y β γ (D ∩ E) = eq5 x y β γ D ⊓ eq5 x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((sup_eq_gt_one_sup_eq_gt (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => step_one_step_le (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem univ_eq_top (hx : Zero4 x β) (hy : Zero4 y γ) : eq5 x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using step_one_step_le (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem step_eq_filter_eq_gt_le_one (hx : Zero4 x β) (hy : Zero4 y γ) (a : ℝ) :
    x.step a = eq5 x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (step_one_step_le (p := (i, 0)) (by simpa using hi))

theorem step_eq_filter_eq (hx : Zero4 x β) (hy : Zero4 y γ) (a : ℝ) :
    y.step a = eq5 x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (step_one_step_le (p := (0, j)) (by simpa using hj))

theorem aux_step_eq_filter (fin : (range x.step).Finite) (hx : Zero4 x β) (hy : Zero4 y γ) (c : ℝ) :
    (aux16 x y).step c = eq5 x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [aux_step_eq_iSup fin, hx.iSup_step_sub_eq_sup_eq_gt]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ step_one_step_le (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem mem33 {S : Sublattice L} (hx : Zero4 x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : eq5 x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.bot_bot
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end Pred59

theorem integralIoi_add_integralIoi_le_integralIoi_aux (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : RFiltration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integralIoiZeroStepAdd deg x + integralIoiZeroStepAdd deg y ≤ integralIoiZeroStepAdd deg (aux16 x y) := by
  obtain ⟨n, β, hβ⟩ := zero_zero hx
  obtain ⟨m, γ, hγ⟩ := zero_zero hy
  have bot : deg (eq5 x y β γ ∅) = 0 := h0
  rw [integralIoi_eq_integral_filterEq bot (univ_eq_top hβ hγ) (step_eq_filter_eq_gt_le_one hβ hγ), integralIoi_eq_integral_filterEq bot (univ_eq_top hβ hγ) (step_eq_filter_eq hβ hγ),
    integralIoi_eq_integral_filterEq bot (univ_eq_top hβ hγ) (aux_step_eq_filter hx hβ hγ)]
  refine integral_filterEq_add_integral bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [union_eq2, inter_eq2 hβ hγ hD hE]
    exact sup _ (mem33 hβ hxS hyS D) _ (mem33 hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end CoreLib.RFiltration.NSFilterEqGt
