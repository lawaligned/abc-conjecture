module

public import Arithmetic.CoreLib.ProjLine.AntitoneEqGt

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def window (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := boxProd fun i : Fin n => s (N - i)

theorem aux384 {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (window s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).oneComapEqGt := mem_boxProd_one_iff_eq_gt_mem _ x

theorem window_le_window3 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    window s n N ≤ window s' n N' := boxProd_le_boxProd fun i => h i

theorem window_add_one_le {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : window s n (N + 1) ≤ window s n N :=
  window_le_window3 fun _ => hs (by omega)

theorem boxProd_eq_window_eqGt (z : M.F) (R : ℕ) : boxProdFinMulEqGt z R = window (eqGt4 z) (2 * R) R := by
  simp only [boxProdFinMulEqGt, window, eqGt4, Int.cast_sub, Int.cast_natCast]

theorem actOn_mulMatrix_pow_one_add_one_eq {n : ℕ} (x : Fin n → M.W) :
    actOn M.W (mulMatrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [actOn_eq_sum_smul, mulMatrix]
  · simp [actOn_eq_sum_smul, mulMatrix, coeff_X_pow, Fin.val_inj]

theorem actOn_trunc_eq {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    actOn M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  actOn_eq_gt (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem actOn_eq {e : ℕ} (j : Fin e) (x : Fin e → M.W) : actOn M.W (coordOf K e j) x () = x j :=
  congrFun (actOn_eq_gt (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SatIsSaturatedNamespace M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def eq19 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.fn125 g n ⊓ window s n N

theorem le_window2 : eq19 𝔟 s g n N ≤ window s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem cons_zero_fin_add {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.fn125 g (n + 1)).1 ↔ x ∈ (𝔟.fn125 g n).1 := by
  rw [← actOn_mulMatrix_pow_one_add_one_eq, ← mem_pullback_one_iff_actOn_mem_one, 𝔟.add_pullback_mulMatrix_pow hg]

theorem add_one_add_one (h : s (N + 1) = ⊥) :
    eq19 𝔟 s g (n + 1) (N + 1) = (eq19 𝔟 s g n N).map (mulMatrix (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, mem_bot_sub_unit_oneComap_iff_eq] using aux384.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(cons_zero_fin_add 𝔟 hg).1 (e.symm ▸ hy.1), aux384.2 fun i => ?_⟩, (actOn_mulMatrix_pow_one_add_one_eq _).trans e⟩
    rw [← idx]
    exact aux384.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [actOn_mulMatrix_pow_one_add_one_eq]
    refine ⟨(cons_zero_fin_add 𝔟 hg).2 hx.1, aux384.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact aux384.1 hx.2 i

theorem add_one_map_trunc (h : s (N - n) = ⊤) :
    (eq19 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = eq19 𝔟 s g n N := by
  have e : window s (n + 1) N = (window s n N).pullback (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [mem_pullback_one_iff_actOn_mem_one, actOn_trunc_eq n.le_succ, aux384, aux384, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, mem_top_sub_unit_oneComap, and_true]
    rfl
  rw [eq19, e, pullback_map_eq_map, 𝔟.map_trunc_eq hg n.le_succ, eq19]

theorem dimOf_add_one_add_one_eq_dimOf (h : s (N + 1) = ⊥) : FinSystem.dimOf (eq19 𝔟 s g (n + 1) (N + 1)) = FinSystem.dimOf (eq19 𝔟 s g n N) := by
  rw [add_one_add_one 𝔟 s hg h, FinSystem.dimOf_eq_dimOf_map (mulMatrix (X ^ 1) n (n + 1)) (eq19 𝔟 s g n N),
    pullback_eq_tov747052_mulMatrix (by simp) n 1 (by simp), inf_bot_eq, FinSystem.dimOf_bot_sub_eq, add_zero]

theorem dimOf_add_one_eq_dimOf_add (h : s (N - n) = ⊤) : FinSystem.dimOf (eq19 𝔟 s g (n + 1) N) = FinSystem.dimOf (eq19 𝔟 s g n N) + 𝔟.fn262 := by
  have ker : Sub.pullback (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ window s (n + 1) N := fun x hx => by
    rw [mem_pullback_one_iff_actOn_mem_one, actOn_trunc_eq n.le_succ, mem_bot_sub_one_iff_eq_zero] at hx
    refine aux384.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, mem_top_sub_unit_oneComap]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := FinSystem.dimOf_eq_dimOf_map (trunc K n (n + 1)) (eq19 𝔟 s g (n + 1) N)
  have h₂ := FinSystem.dimOf_eq_dimOf_map (trunc K n (n + 1)) (𝔟.fn125 g (n + 1))
  rw [add_one_map_trunc 𝔟 s hg h, eq19, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.map_trunc_eq hg n.le_succ, 𝔟.dimOf_eq_mul hg, 𝔟.dimOf_eq_mul hg] at h₂
  push_cast at h₂
  rw [eq19]
  linarith

theorem dimOf_add_one_sub (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    FinSystem.dimOf (eq19 𝔟 s g (n + 1) N) - FinSystem.dimOf (eq19 𝔟 s g (n + 1) (N + 1)) = 𝔟.fn262 := by
  rw [dimOf_add_one_add_one_eq_dimOf 𝔟 s hg h₀, dimOf_add_one_eq_dimOf_add 𝔟 s hg h₁, add_sub_cancel_left]

end ProjLine.NSDimOfEq
end CoreLib
