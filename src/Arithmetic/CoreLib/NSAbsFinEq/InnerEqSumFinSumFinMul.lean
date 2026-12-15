module

public import Arithmetic.CoreLib.NSAbsFinEq.ZeroLeLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.ValLatticePlace2Cls
open Function (update update_of_ne)

variable {R : UltrafilterFilterLeAtTopImp} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def fn175 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : ConeActMulAction R) {V : σ ⊕ Fin m × Fin 2 → impOmegaImp}

theorem ext_eq_comp_inl (h : ConeActMulAction.fn2 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.field122 V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem inner__eq_sum_fin_sum_fin_mul (h : ConeActMulAction.fn2 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    inner_ (W.K V (fn175 σ y l)) (W.K V (fn175 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.inner__eq_sum_fin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [fn175, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [fn175, e]

theorem update_inl_eq [DecidableEq σ] {α : σ} {Z : impOmegaImp} (h : ConeActMulAction.fn2 R V) (h' : ConeActMulAction.fn2 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (fn175 σ y l) = W.K V (fn175 σ y l) :=
  W.eq129 h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def eqGtAdd (R : UltrafilterFilterLeAtTopImp) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem filterLe_eqGt {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.FilterLeAnd w) (hw' : R.FilterLeAnd w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.FilterLeAnd (eqGtAdd R w' b) := by
  refine filterLe2 hw' hw ?_
  filter_upwards [h2, zero_le_log4] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [eqGtAdd, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem struct_elim_fin_eq {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (h6 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    Struct23 R u (Sum.elim z fun k : Fin m × Fin 2 => eqGtAdd R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  ne4 := Sum.inl_ne_inr
  ne3 := Sum.inl_ne_inr
  ne5 := Sum.inl_injective.ne h6
  ne7 := by simp
  ne2 := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, zero_le_log4] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, zero_le_log4] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end CoreLib.NSAbsFinEq.ValLatticePlace2Cls
