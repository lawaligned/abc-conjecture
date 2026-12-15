module

public import Arithmetic.CoreLib.NSAbsFinEq.ConeActMulAction
public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

theorem sum_fin_top_mul {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem totalOf_top_eq_mul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : totalOf n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [totalOf]
  | succ m => simpa [totalOf, mul_assoc] using sum_fin_top_mul m.succ_pos t fun j => (j + 1) * κ
theorem eq_zero87 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : fn162 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem eq_add_one {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : fn162 a l = a l + fn162 a (l + 1) := by
  rw [fn162, fn162, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem add_eq18 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : fn162 (a + a') l = fn162 a l + fn162 a' l := by
  rw [fn162, fn162, fn162, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem top_le2 (n : ℕ) (t : ℝ≥0) (l : ℕ) : fn162 (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [fn162]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using sum_fin_top_mul hn t fun _ => 1
theorem add_one_eq_add (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem field_add_one (n i : ℕ) : field33 (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, fn162 (wt n (i + 1)) l ≤ fn162 (wt n i) l + 1 := fun l => by
    rw [add_one_eq_add, add_eq18]
    exact add_le_add le_rfl (top_le2 n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [add_one_eq_add, add_eq18]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := eq_add_one (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [eq_zero87 _ h]
      exact zero_le
theorem sum_mul_eqMin_mul {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * eqMin σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, eqMin, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem sum_mem_range_sum2 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem sum_fin_sum_fin (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := sum_mem_range_sum2 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace ConeActMulAction
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R)
def fn2 {σ : Type} [Fintype σ] (R : UltrafilterFilterLeAtTopImp) (Z : σ → impOmegaImp) : Prop := (∀ α, ∃ z, R.Pred45 (Z α) z) ∧ R.EqGtISup Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → impOmegaImp}
theorem fn2.aux433 {z} (h : R.LocAndFilterLe Z z) : fn2 R Z := ⟨fun α => ⟨_, h.pred16 α⟩, h.eqGt33⟩
theorem fn2.loc2 (h : fn2 R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem fn2.comp (h : fn2 R Z) (e : τ ↪ σ) : fn2 R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.loc2 e⟩
theorem fn2.eq_gt [DecidableEq σ] (h : fn2 R Z) {α γ : σ} (h6 : α ≠ γ) {β χ : impTheoremOmega} (hβ : R.Exists2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.Pred45 (β • Z α + χ • Z γ) z) :
    fn2 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.eq_gt h.loc2 h6 hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem smul_zero_eq_zero3 (g : ProjectiveVarieties) : g • (0 : W.X) = 0 := by
  rw [← MetricSpaceZeroMulAction.zero_smul' (0 : W.X), W.projectiveVarietiesGeZero, MetricSpaceZeroMulAction.zero_smul', MetricSpaceZeroMulAction.zero_smul']
theorem dist_smul_eq_dist2 (g : ProjectiveVarieties) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulAction.dist_pow_eq_integral_pow, MetricSpaceZeroMulAction.dist_pow_eq_integral_pow, W.inner_SmulEqInner_, W.inner_SmulEqInner_, W.inner_SmulEqInner_]
theorem zero_eq_zero10 (h : fn2 R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  rw [← hc, c.zero_eq_zero7]
theorem add_eq7 (h : fn2 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  rw [← hc, c.add_eq_add]
theorem smul_eq_smul10 (h : fn2 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  rw [← hc, c.smulEq2]
theorem inner__eq_sum_fin (h : fn2 R Z) (a b) : inner_ (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  rw [← hc, c.inner__eq_sum_mul, sum_mul_eqMin_mul]
theorem dist_pow_eq_sum_fin_sum_fin (h : fn2 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  rw [← hc, c.dist_comb_pow_eq, sum_mul_eqMin_mul]
theorem continuous9 (h : fn2 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  exact hc ▸ c.continuous_comb
theorem comp_eq_gt_one (h : fn2 R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.field122 Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem eq129 {Z' : σ → impOmegaImp} (h : fn2 R Z) (h' : fn2 R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra h6
    exact hp ⟨⟨p.1, p.2, h6⟩, rfl⟩
  rw [W.field122 Z i a h.1 h.2 off, W.field122 Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem eq_gt_one_eq [DecidableEq σ] (h : fn2 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.field122 Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem eq_unit_eq_gt {X Y : impOmegaImp} (h : fn2 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.add_eq7 h, W.eq_gt_one_eq h 0 fun j => a (0, j), W.eq_gt_one_eq h 1 fun j => a (1, j)]
  rfl
theorem eq_smul_one {X z} (h : R.Pred45 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.smul_eq_smul10 (fn2.aux433 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem inner__one_eq_totalOf (h : fn2 R Z) (a) (α : σ) : inner_ (W.K Z a) (W.ζ 1 (Z α)) = totalOf R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.eq_gt_one_eq h α (top R.n 1), W.inner__eq_sum_fin h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := sum_fin_top_mul j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem nrm_eq_mul_sqrt {X z} (h : R.Pred45 X z) (t : ℝ≥0) : nrm (W.ζ t X) = t * √W.mulDefEqFieldSub := by
  have one : nrm (W.ζ 1 X) ^ 2 = W.mulDefEqFieldSub := by
    rw [MetricSpaceZeroMulAction.nrm_pow_eq]
    exact (W.inner__one_eq_totalOf (fn2.aux433 h) _ ()).trans ((totalOf_top_eq_mul _ _).trans (one_mul _))
  rw [W.eq_smul_one h, MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm, ← one, Real.sqrt_sq dist_nonneg]
theorem add12 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem zero_eq8 : W.D 0 = 0 := by
  rw [← MetricSpaceZeroMulAction.zero_smul' (0 : W.X), W.smul_eq_mul2, NNReal.coe_zero, zero_mul]
theorem le_sum_totalOf_eq {z : σ → ℕ → ℝ} (h : ∀ α, R.Pred45 (Z α) (z α)) (hi : R.EqGtISup Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, totalOf R.n W.κ (fun j => a (α, j)) * R.fn65 (z α) := by
  classical
  have eqGt5 : fn2 R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, totalOf R.n W.κ (fun j => a (α, j)) * R.fn65 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.zero_eq_zero10 eqGt5)).trans W.zero_eq8).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.add_eq7 eqGt5, W.eq_gt_one_eq eqGt5 α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.add12 _ _).trans (add_le_add (W.field143 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem inv2 {Z' : σ → impOmegaImp} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.EqGt Z Z') :
    ∃ g : ProjectiveVarieties, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.Pred45 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UltrafilterFilterLeAtTopImp.eqFilter_smul l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.field162 _ g a hf]
  exact W.field139 _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (ModP.Loc.piProd fun α => l' α i).comp (f γ i)) fun γ => UltrafilterFilterLeAtTopImp.EqFilterEqGtRealAbs.comp hg (f γ)
end ConeActMulAction

end CoreLib.NSAbsFinEq
