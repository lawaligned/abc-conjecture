module

public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2
import Arithmetic.CoreLib.NSAbsFinEq.OneLeLog
import Arithmetic.CoreLib.NSAbsFinEq.IsUniformEqGtCoordOf

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

namespace UltrafilterFilterLeAtTopImp
open NSPred7 NSAux24
variable {R : UltrafilterFilterLeAtTopImp} {κ τ : Type} [Fintype κ] [Fintype τ]
structure Struct13 (R : UltrafilterFilterLeAtTopImp) (X Y : κ → impOmegaImp) (W : τ → impOmegaImp) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  locAnd : R.LocAndFilterLe (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  filterEqAdd : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  filterLeAnd : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.fn65 fun i => Real.log (u i)
  filterLe : R.FilterLeAnd y
  size : R.FilterLeAnd fun i => x i + Real.log (u i)
variable {X Y : κ → impOmegaImp} {W : τ → impOmegaImp} {x y w u}

private theorem Struct13.tendsto_eq_gt_log3 (h : R.Struct13 X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.fn65 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.filterLe.2
  refine (Exists2.tendsto_eq_gt_log_eq ⟨c, ?_⟩).1
  filter_upwards [hc, h.filterLeAnd, one_le_log2] with i hc hu tendstoAtTop
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem Struct13.tendsto_eq_gt_div_filter (h : R.Struct13 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.fn65 y)) := by
  have := h.filterLe.tendsto6.add (tendsto_eq_gt_log_div_filter_zero.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.filterEqAdd.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem Struct13.tendsto_eq_gt_add_log_div_filter (h : R.Struct13 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.fn65 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendsto_eq_gt_log3

private theorem Struct13.tendsto_eq_gt_sub (h : R.Struct13 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.fn65 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendsto_eq_gt_log3

private theorem Struct13.one_le_and_mul_le_exp_and (h : R.Struct13 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.filterEqAdd, h.filterLeAnd, one_le_log2, zero_lt7] with i hx hu hl tendstoAtTop
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log tendstoAtTop, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem Struct13.one_le_and_mul2 (h : R.Struct13 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendsto_eq_gt_log_div_filter_zero (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.filterEqAdd, h.filterLeAnd, one_le_log2, zero_lt7, h3.eventually_lt h.tendsto_eq_gt_log3 h.depth]
    with i hx hu hl tendstoAtTop hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right tendstoAtTop] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log tendstoAtTop, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem Struct13.filterLe_eq_gt_add (h : R.Struct13 X Y W x y w u) : R.FilterLeAnd fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.filterLe.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.filterEqAdd, one_le_log2] with i h₁ h₂ h₃
    linarith

private theorem eq_gt_one_smul (Z : impOmegaImp) : fn274 (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem Struct13.pred_add_smul_eq (h : R.Struct13 X Y W x y w u) (k : κ) :
    R.Pred45 (X k + fn274 u • Y k) fun i => y i + Real.log (u i) := by
  have := pred_smul_add_smul h.locAnd (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.one_le_and_mul2 h.filterLe_eq_gt_add
  rwa [eq_gt_one_smul, add_comm] at this
theorem Struct13.pred_smul_add_eq (h : R.Struct13 X Y W x y w u) (k : κ) :
    R.Pred45 (fn274 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := pred_smul_add_smul h.locAnd (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.one_le_and_mul_le_exp_and h.size
  rwa [eq_gt_one_smul] at this
theorem Struct13.eq_gt_log_le (h : R.Struct13 X Y W x y w u) : R.fn65 (fun i => Real.log (u i)) ≤ R.fn65 y ∧ R.fn65 x = R.fn65 y ∧
    R.fn65 (fun i => x i + Real.log (u i)) = R.fn65 y + R.fn65 (fun i => Real.log (u i)) ∧
    R.fn65 (fun i => y i + Real.log (u i)) = R.fn65 y + R.fn65 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_eq_gt_log3 h.filterLe.tendsto6 ?_, eq521 h.tendsto_eq_gt_div_filter,
    eq521 (h.tendsto_eq_gt_add_log_div_filter h.tendsto_eq_gt_div_filter), eq521 (h.tendsto_eq_gt_add_log_div_filter h.filterLe.tendsto6)⟩
  filter_upwards [h.filterLeAnd, one_le_log2, zero_lt7] with i hu hl tendstoAtTop
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) tendstoAtTop.le
theorem Struct13.impOne_elim_eq_gt_add_smul_elim (h : R.Struct13 X Y W x y w u) :
    R.ImpOneLe (Sum.elim (fun k => X k + fn274 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.fn65 y + R.fn65 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.fn65 y - R.fn65 fun i => Real.log (u i)) fun β => R.fn65 (w β))) := by
  have hswap : R.LocAndFilterLe (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.locAnd.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    impOne_elim_eq_gt hswap h.one_le_and_mul2 (h.tendsto_eq_gt_add_log_div_filter h.filterLe.tendsto6) (h.tendsto_eq_gt_sub h.tendsto_eq_gt_div_filter)
theorem Struct13.impOne_elim_eq_gt_smul_add_elim (h : R.Struct13 X Y W x y w u) :
    R.ImpOneLe (Sum.elim (fun k => fn274 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.fn65 y + R.fn65 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.fn65 y - R.fn65 fun i => Real.log (u i)) fun β => R.fn65 (w β))) :=
  impOne_elim_eq_gt h.locAnd h.one_le_and_mul_le_exp_and (h.tendsto_eq_gt_add_log_div_filter h.tendsto_eq_gt_div_filter) (h.tendsto_eq_gt_sub h.filterLe.tendsto6)
theorem struct_smul_of_exists {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → impOmegaImp} (l : ∀ α i, Loc (Z α i))
    (fn170 : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.EqGtISupMapEq Z fun α i => ∏ b with c b = fn170 α, Q b i) :
    ∃ H : κ → Set ProjectiveVarieties, ExistsProjectiveVarietiesImp H ∧ ∀ b, ∀ g ∈ H b, ∀ α, fn170 α = c b → R.Struct (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset CoordIdx := fun b i => Finset.univ.image fun α => ModP.coordIdx (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    aux178 fn170 c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (EqFilterEq.eq_gt_mul2 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end UltrafilterFilterLeAtTopImp

end CoreLib.NSAbsFinEq
