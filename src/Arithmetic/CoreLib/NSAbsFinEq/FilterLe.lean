module

public import Arithmetic.CoreLib.NSAbsFinEq.FilterLeEqGtAdd

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSDivNeAnd

variable {R : UltrafilterFilterLeAtTopImp} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev DivNeAnd (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (h6 : α ≠ γ) : Unit ⊕ Unit ⊕ DivNeAnd α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, h6.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', h6.symm]

omit [Fintype σ] in
theorem elim_eq_gt_elim {β : Type} (h6 : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : DivNeAnd α γ => f δ) ∘ (split h6).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split h6).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, h6.symm]

theorem sum_update_sub_add (h6 : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have h8 : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, h6, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne h6.symm, Function.update_self, h6.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [h8, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem struct_unit_eq_gt_eq_gt_divNe (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.fn65 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLeAnd fun i => z α i + Real.log (u i)) :
    R.Struct13 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : DivNeAnd α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, eqGt5.2.1 γ, h2⟩
  convert eqGt5.comp (split h6).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl

theorem filterLe3 {w w' y : ℕ → ℝ} (hw : R.FilterLeAnd w) (hw' : R.FilterLeAnd w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.FilterLeAnd y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀

theorem locAnd7 (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ) {χ : impTheoremOmega}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.LocAndFilterLe (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UltrafilterFilterLeAtTopImp.locAnd_update_eq_gt eqGt5 α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ h6.symm)) ⟨1, ?_⟩).1
  refine UltrafilterFilterLeAtTopImp.EqFilterEq.mono' (eqGt5.pred16 γ).fn45 (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, NSPred7.zero_lt7] with i hi tendstoAtTop
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ tendstoAtTop, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg tendstoAtTop.le (abs_nonneg (χ i : ℝ)))
  linarith

end CoreLib.NSAbsFinEq.NSDivNeAnd
