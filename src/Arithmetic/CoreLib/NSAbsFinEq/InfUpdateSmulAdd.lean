module

public import Arithmetic.CoreLib.NSAbsFinEq.UpdateLinFormEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSDivNeAnd

open ConeActMulAction

variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem impOne_update_eq_gt (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ) {L Y : impOmegaImp} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.ImpOneLe (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : DivNeAnd α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.fn65 (z δ)))) :
    R.ImpOneLe (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.fn65 (z δ)) γ q) α p) := by
  rw [← elim_eq_gt_elim h6, ← elim_eq_gt_elim h6]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, eqGt5.1 δ]

theorem fin_update_add_smul_eq_fin (hn : 0 < R.n) (h : (fn3.fin u).IsValid R) (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ)
    (hP : R.Struct13 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : DivNeAnd α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + fn274 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, x2, -, x3⟩ := hP.eq_gt_log_le
  have hL := hP.pred_add_smul_eq ()
  have eq37 := (fn2.aux433 eqGt5).eq_gt h6 (β := 1) (χ := fn274 u) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at eq37
  refine update_linForm_eq W hn h hP.depth eqGt5 h6 (hP.filterEqAdd.mono fun _ h => h.ge) x2 hdt hw hL x3 (eqGt5.pred16 γ) rfl
    (by rw [Function.update_eq_self]; rfl) eq37.2 ?_ rfl
  have un := impOne_update_eq_gt eqGt5 h6 (hL.1 ()) (eqGt5.1 γ) hP.impOne_elim_eq_gt_add_smul_elim
  rwa [Function.update_eq_self] at un

theorem inf_update_smul_add (hn : 0 < R.n) (h : (fn3.inf u).IsValid R) (eqGt5 : R.LocAndFilterLe Z z) (h6 : α ≠ γ)
    (hP : R.Struct13 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : DivNeAnd α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : field33 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (fn274 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, x2, x3, -⟩ := hP.eq_gt_log_le
  have hL := hP.pred_smul_add_eq ()
  have eq37 : fn2 R (Function.update (Function.update Z γ (Z α)) α (fn274 u • Z α + Z γ)) := by
    have x4 := ((fn2.aux433 eqGt5).comp (Equiv.swap α γ).toEmbedding).eq_gt h6 (β := 1) (χ := fn274 u)
      (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert x4 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, h6.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine update_linForm_eq W hn h hP.depth eqGt5 h6 (hP.filterEqAdd.mono fun _ h => h.ge) x2 hdt hw hL x3 (eqGt5.pred16 α) x2
    rfl eq37.2 (impOne_update_eq_gt eqGt5 h6 (hL.1 ()) (eqGt5.1 α) hP.impOne_elim_eq_gt_smul_add_elim) ?_
  have eq_gt := W.field153 _ γ α (-fn274 u) 1 w h6.symm eq37.1 eq37.2 h.2.1.sub6 (UltrafilterFilterLeAtTopImp.exists_eq_gt 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [h6.symm] using eqGt5.pred16 γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) eq_gt
  rw [Function.update_comm h6, Function.update_idem]
  simp [h6.symm, fn3.linForm]

end CoreLib.NSAbsFinEq.NSDivNeAnd
