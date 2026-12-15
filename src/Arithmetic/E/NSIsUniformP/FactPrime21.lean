import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.IndepPaired

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid CoreLib.ModP.NSPred10 MetricCone

private theorem eq_and_eq10 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y) {A D : Omega → Γ} {Z : Omega → Δ}
    {z : W.M.F} (hz : DependsOnRV Z z) (t : Pred9 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.dependsOnRV t.isUniform2).mono (factorsThru_paired3 A Z)
  have x2 := hz.mono (factorsThru_paired A Z)
  have n := hy.inPolar D t.isUniform3
  have h6 := hy.eqv.dependsOnRV t.isUniform3
  exact ⟨by rw [(dist_eq_dist_and_eq t.indep_paired2 n h6 fx x2).2, eq70 (y D)],
    by rw [eq70 (x A), (dist_eq_dist_and_eq t.indep_paired2 n h6 x2 fx).2]⟩

private theorem dist_eq_gt_add {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y) {A D : Omega → Γ} {Z : Omega → Δ}
    {z : W.M.F} {a : ℝ} (hz : DependsOnRV Z z) (h : IsUniformPairedImp a x y) (t : Pred9 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(eq_and_eq10 hx hy hz (t.left Prod.fst)).1, (eq_and_eq10 hx hy hz t).1]
  exact (dist_le_dist _ _ _).trans (h _ _ t.isUniform)

private theorem dist_eq_gt_add_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y) {A D : Omega → Γ} {Z : Omega → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : DependsOnRV Z z) (h : IsUniformImpIndep b y Z f z) (t : Pred9 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(eq_and_eq10 hx hy hz (t.right f)).2, (eq_and_eq10 hx hy hz t).2]
  exact (dist_le_dist _ _ _).trans (h _ t.isUniform3 t.indep2)

theorem factPrime26 : FactPrimeNeZero4 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := pred62 hE hi
  have elimEqGtInlElim : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : DependsOnRV (paired E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.dependsOnRV (shift hE hi f).1).mono (factorsThru (fun q : Γ × Δ => q.1 + f q.2) (paired E Z))
  have x2 := hz.mono (factorsThru_paired E Z)
  rw [← (dist_eq_dist_and_eq t.indep_paired2 (hy.inPolar D t.isUniform3) (hy.eqv.dependsOnRV t.isUniform3) ((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ x2)
    ((zeroZero_abs_dependsOnRV_and _).1.box _ ((hx.dependsOnRV hE).mono (factorsThru_paired3 E Z)) _ x2)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    dist_eq_gt_add hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    dist_eq_gt_add_le hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    dist_eq_gt_add hx hy hz h (t.right f)
  have s₄ := dist_eq_gt_add_le hx hy hz h' t (x := x) (A := E)
  rw [elimEqGtInlElim] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end Arithmetic2.E.NSIsUniformP
