module

public import Arithmetic.CoreLib.NSAbsFinEq.FintypeImpUniv
import Arithmetic.CoreLib.NSAbsFinEq.InfUpdateSmulAdd

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

open ConeActMulAction

private theorem filterLe_eq_gt_add_mul_log_and {R : UltrafilterFilterLeAtTopImp} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.FilterLeAnd w) (hw' : R.FilterLeAnd w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.FilterLeAnd (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.FilterLeAnd (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have tendstoAtTop := (UltrafilterFilterLeAtTopImp.tendsto_filter_atTop (R := R)).eventually_ge_atTop 1
  have h8 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    tendstoAtTop.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨NSDivNeAnd.filterLe3 hw hw' ?_, NSDivNeAnd.filterLe3 hw hw' ?_, ?_, ?_⟩
  · filter_upwards [h8, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [h8, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [tendstoAtTop, h8, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [tendstoAtTop, hu, h8, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace FintypeDecidableEqImp
variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c)
theorem update_linForm_eq2 (hn : 0 < R.n) {𝔭 : fn3} (h : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → impOmegaImp} {z} (eqGt5 : R.LocAndFilterLe Z z) {α γ : σ} (h6 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLeAnd fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.linForm (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := NSDivNeAnd.struct_unit_eq_gt_eq_gt_divNe eqGt5 h6 h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact NSDivNeAnd.fin_update_add_smul_eq_fin W hn h eqGt5 h6 hP hw
  | inf u => exact NSDivNeAnd.inf_update_smul_add W hn h eqGt5 h6 hP hw

private theorem fin_update_add_smul (hn : 0 < R.n) {u : ℕ → ℕ} (h : (fn3.fin u).IsValid R) (hd : 0 < (fn3.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → impOmegaImp} {v} (hV : R.LocAndFilterLe V v) {α γ ξ : σ} (ne5 : α ≠ γ) (h8 : α ≠ ξ)
    (h9 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) (statement_eq : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + fn274 u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, x3, x4, x2⟩ := filterLe_eq_gt_add_mul_log_and (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have h10 : R.FilterLeAnd fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : field33 (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_eq] using hw
  have levels : ∀ l, fn162 (fun j => w (α, j)) l ≤ fn162 (fun j => w (ξ, j)) l := fun l => by simp only [statement_eq, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : impTheoremOmega) i ≠ 0 := by simp
  have x5 := NSDivNeAnd.locAnd7 hV h8 (χ := -1) (by simpa [hξ] using x4)
  have x6 := NSDivNeAnd.locAnd7 hV ne5 (χ := fn274 u) (by simpa using x2)
  set V₁ := Function.update V α (V α + (-1 : impTheoremOmega) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + fn274 u • V γ) with hV₂
  have size₁ : R.Pred45 ((1 : impTheoremOmega) • V α + (-1 : impTheoremOmega) • V ξ) (v α) := by simpa [hV₁] using x5.pred16 α
  have size₂ : R.Pred45 (V α + fn274 u • V γ) (v α) := by simpa [hV₂] using x6.pred16 α
  have eq37 := (fn2.aux433 x5).eq_gt h9 (β := 1) (χ := fn274 u) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) one
    ⟨_, by simpa using (NSDivNeAnd.struct_unit_eq_gt_eq_gt_divNe (u := u) x5 h9 h.1 hd hx h10).pred_add_smul_eq ()⟩
  rw [one_smul] at eq37
  set V₃ := Function.update V₁ ξ (V₁ ξ + fn274 u • V₁ γ) with hV₃
  have sum : (1 : impTheoremOmega) • V₃ α + (1 : impTheoremOmega) • V₃ ξ = V α + fn274 u • V γ := by
    simp [hV₃, hV₁, h8, h8.symm, ne5.symm]
  have last : Function.update V₃ α (V α + fn274 u • V γ) = Function.update V₂ ξ (V₂ ξ + fn274 u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, h8.symm, ne5.symm, Function.update_comm h8]
  have h11 := W.field153 V α ξ 1 (-1) w h8 (fn2.aux433 hV).1 hV.eqGt33 (UltrafilterFilterLeAtTopImp.exists_eq_gt 1)
    (UltrafilterFilterLeAtTopImp.exists_eq_gt (-1)) one ⟨_, size₁⟩ levels
  have h14 := W.field153 V₃ α ξ 1 1 w h8 eq37.1 eq37.2 (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at h11
  rw [sum, last] at h14
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + fn274 u • V₂ γ)) w) :=
        (W.update_linForm_eq2 hn h hd x6 h9 hx h10 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [h14]
    _ = W.ν _ (W.K V₁ w) := W.update_linForm_eq2 hn h hd x5 h9 hx h10 w hw'
    _ = W.ν _ (W.K V w) := by rw [h11]

theorem pred_fin_univ (hn : 0 < R.n) {u : ℕ → ℕ} (h : (fn3.fin u).IsValid R) (hd : 0 < (fn3.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLeAnd w) (hw' : R.FilterLeAnd w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulAction.Pred28 (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y h6 eqGt5 hα hγ _ hy
  subst hα hγ
  obtain ⟨field79, -, -, x2⟩ := filterLe_eq_gt_add_mul_log_and (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toConeActMulAction.dist_le5 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UltrafilterFilterLeAtTopImp.locAnd_elim_eq_gt eqGt5.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => field79
  have locAnd := hX (fun δ _ x => x δ) z eqGt5
  have x3 := NSDivNeAnd.locAnd7 locAnd (α := .inl α) (γ := .inl γ) (by simpa) (χ := fn274 u) (by simpa using x2)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + fn274 u • V (.inl γ)) with hV'
  have eq37 := fn2.aux433 locAnd
  have h8 := fn2.aux433 x3
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have h9 : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + fn274 u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, h8, eq37, W.fintypeImp_univ hn h hd _ _ x3 fun _ => trivial,
    W.fintypeImp_univ hn h hd _ _ locAnd fun _ => trivial, ?_, W.field122 V _ A eq37.1 eq37.2 h9, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.field122 V' _ A h8.1 h8.2 h9, restrict]
    rfl
  · rw [W.toConeActMulAction.eq_gt_one_eq h8 (.inr l) fun j => y (α, j), W.toConeActMulAction.eq_gt_one_eq eq37 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toConeActMulAction.eq_gt_one_eq h8 (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricSpaceZeroMulAction.nrm_pow_eq, W.toConeActMulAction.inner__eq_sum_fin (fn2.aux433 (x3.pred16 (.inr l))), Fintype.sum_unique]
  · refine (W.toConeActMulAction.inner__eq_sum_fin h8 _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (fin_update_add_smul W hn h hd locAnd (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end FintypeDecidableEqImp

end CoreLib.NSAbsFinEq
