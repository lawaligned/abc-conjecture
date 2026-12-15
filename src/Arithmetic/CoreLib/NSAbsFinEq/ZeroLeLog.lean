module

public import Arithmetic.CoreLib.NSAbsFinEq.UpdateLinFormEq2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.ValLatticePlace2Cls
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : UltrafilterFilterLeAtTopImp} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → impOmegaImp} {z : ρ → ℕ → ℝ}

theorem locAnd_update_eq_gt_add_eq_gt (h : R.LocAndFilterLe V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.Pred45 (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.LocAndFilterLe (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UltrafilterFilterLeAtTopImp.locAnd_update_eq_gt h α f hf ⟨1, UltrafilterFilterLeAtTopImp.EqFilterEq.mono' hs.fn45 (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_gt_atTop 0] with i hi tendstoAtTop
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ tendstoAtTop, ← Real.exp_log tendstoAtTop, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem locAnd_update_add (h : R.LocAndFilterLe V z) {α γ : ρ} (h6 : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocAndFilterLe (update V α (V α + V γ)) z :=
  locAnd_update_eq_gt_add_eq_gt h α (fun _ x => x γ) (fun _ _ _ e => e γ h6.symm) (h.pred16 γ) hle

theorem update_add_eq (W : ConeActMulAction R) (h : ConeActMulAction.fn2 R V) {α γ : ρ} (h6 : α ≠ γ)
    (hs : ∃ s, R.Pred45 (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, fn162 (fun j => b (α, j)) l ≤ fn162 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.field153 V α γ 1 1 b h6 h.1 h.2 (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure Struct23 (R : UltrafilterFilterLeAtTopImp) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  ne4 : α ≠ p
  ne3 : α ≠ q
  ne5 : α ≠ γ
  ne7 : p ≠ q
  ne2 : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem zero_le_log4 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_ge_atTop 1).mono fun _ tendstoAtTop => Real.log_nonneg tendstoAtTop

theorem filterLe2 {x y w : ℕ → ℝ} (hy : R.FilterLeAnd y) (hw : R.FilterLeAnd w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLeAnd x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem Struct23.filterLe_eq_gt_add_log (s : Struct23 R u z α p q γ) (h : R.LocAndFilterLe V z) : R.FilterLeAnd fun i => z p i + Real.log (u i) := by
  refine filterLe2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, zero_le_log4] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem Struct23.field35 (s : Struct23 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, zero_le_log4] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem Struct23.pred16 (s : Struct23 R u z α p q γ) (hu : (fn3.inf u).IsValid R) (h : R.LocAndFilterLe V z) :
    R.Pred45 (fn274 u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.ne7, absurd e.symm s.ne7, rfl]⟩
  have eqGtEqGt3 : R.Struct13 (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → impOmegaImp) (z p) (z q) Empty.elim u :=
    { locAnd := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      filterEqAdd := s.pair.mono fun _ h => h.1
      filterLeAnd := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      filterLe := h.2.1 q
      size := s.filterLe_eq_gt_add_log h }
  exact eqGtEqGt3.pred_smul_add_eq ()

theorem Struct23.locAnd_update_add_smul (s : Struct23 R u z α p q γ) (hu : (fn3.inf u).IsValid R) (h : R.LocAndFilterLe V z) :
    R.LocAndFilterLe (update V α (V α + (fn274 u • V p + V q))) z :=
  locAnd_update_eq_gt_add_eq_gt h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.ne4.symm, e q s.ne3.symm])
    (s.pred16 hu h) s.top

variable {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem inf_update_add_smul (hn : 0 < R.n) (hu : (fn3.inf u).IsValid R) (s : Struct23 R u z α p q γ) (h : R.LocAndFilterLe V z)
    (hpq : field33 (fun j => w (p, j)) fun j => w (q, j)) (h8 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (fn274 u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.locAnd_update_add_smul hu h
  have one2 := W.update_linForm_eq2 hn hu (hu.2.2 u rfl) h s.ne7 s.pair (s.filterLe_eq_gt_add_log h) w hpq
  have back := W.update_linForm_eq2 hn hu (hu.2.2 u rfl) h' s.ne7 s.pair (s.filterLe_eq_gt_add_log h) w hpq
  have eq37 : ConeActMulAction.fn2 R (update V p (fn274 u • V p + V q)) := by
    have := (ConeActMulAction.fn2.aux433 h).eq_gt s.ne7 (β := fn274 u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.pred16 hu h⟩
    simpa only [one_smul] using this
  have flat := update_add_eq W.toConeActMulAction eq37 s.ne4 (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.ne4] using h'.pred16 α⟩ fun l => by simp only [h8, le_refl]
  simp only [fn3.linForm, update_of_ne s.ne4.symm, update_of_ne s.ne3.symm] at one2 back
  rw [update_self, update_of_ne s.ne4, update_comm s.ne4.symm] at flat
  rw [← back, flat, one2]

theorem inf_update_add_eq (hn : 0 < R.n) (hu : (fn3.inf u).IsValid R) (s : Struct23 R u z α p q γ) (h : R.LocAndFilterLe V z)
    (hpq : field33 (fun j => w (p, j)) fun j => w (q, j)) (h8 : ∀ j, w (α, j) = w (p, j))
    (h9 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → impOmegaImp}, R.LocAndFilterLe V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    update_add_eq W.toConeActMulAction (.aux433 h') s.ne2
      ⟨_, by simpa only [update_self] using (locAnd_update_add h' s.ne2 s.low).pred16 q⟩ fun l => by simp only [h9, le_refl]
  have h' := locAnd_update_add h s.ne5 s.field35
  rw [← inf_update_add_smul W hn hu s h' hpq h8, ← low (s.locAnd_update_add_smul hu h'), ← low h,
    ← inf_update_add_smul W hn hu s (locAnd_update_add h s.ne2 s.low) hpq h8]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.ne4.symm, update_of_ne s.ne3.symm, update_of_ne s.ne5.symm,
    update_of_ne s.ne3, update_of_ne s.ne7, update_comm s.ne3]
  congr 1
  abel

end CoreLib.NSAbsFinEq.ValLatticePlace2Cls
