module

public import Arithmetic.CoreLib.ModP.Count
import Arithmetic.CoreLib.ModP.SumEqInftyAdd

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace CoreLib.ModP
namespace NSAddEq
open MetricCone ProjLine Classical
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}

abbrev zeroOnePointOneOnePoint (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section Sec132
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem nrm_frobLimit_eq_nrm (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    nrm (frobLimit p N w s) = nrm (frobLimit p N z s) := by
  rw [← frobLimit_image_smul_eq p N z s γ, nrm_frobLimit_eq_nrm_frobLimit p N w s (γ • s), hN]
  refine congrArg nrm (frobLimit_eq_frobLimit2 p N _ _ _ fun v fn94 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ fn94)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem nrm_frobLimit_zeroOne_eq (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    nrm (frobLimit p (zeroOnePointOneOnePoint K) w s) = nrm (frobLimit p (zeroOnePointOneOnePoint K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine nrm_frobLimit_eq_nrm γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem nrm_frobLimit_zeroOne_eq_nrm_frobLimit_zeroOne (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    nrm (frobLimit p (zeroOnePointOneOnePoint K) w s) = nrm (frobLimit p (zeroOnePointOneOnePoint K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine nrm_frobLimit_eq_nrm γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end Sec132

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem ptEmb_zero_zMod_onePoint : ptEmb 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    ptEmb 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ ptEmb (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem mapPt_eq_zeroOne : mapPtEmbDef 2 K = zeroOnePointOneOnePoint K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [mapPtEmbDef, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, ptEmb_zero_zMod_onePoint.1, ptEmb_zero_zMod_onePoint.2.1, ptEmb_zero_zMod_onePoint.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem frobLimit_mapPt_invFun_eq {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobLimit 2 (mapPtEmbDef 2 K) (invFunPtEmbVariable 2 y) s = frobLimit 2 (zeroOnePointOneOnePoint K) w s := by
  rw [mapPt_eq_zeroOne]
  refine frobLimit_eq_frobLimit2 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨ptEmb_zero_zMod_onePoint (K := K).1 ▸ invFun_ptEmb_eq y _, ptEmb_zero_zMod_onePoint (K := K).2.1 ▸ invFun_ptEmb_eq y _, invFun_ptEmb_eq y ∞⟩

theorem frobLimit_mapPt_invFun_zero (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobLimit 2 (mapPtEmbDef 2 K) (invFunEqGt 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [invFunEqGt, frobLimit_mapPt_invFun_eq (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    frobLimit_eq_frobLimit3 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), frobLimit_eq 2 _ s ne]
  simp

theorem sum_nrm_zero_one (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobLimit 2 (zeroOnePointOneOnePoint K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, nrm (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, nrm (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, nrm (z j a) ^ 2 ≤
      nrm (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      frobLimit 2 (mapPtEmbDef 2 K) (invFunPtEmbVariable 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, frobLimit_mapPt_invFun_eq h₀ h₁ h]
  let c : OppositePair M := ⟨0, 0, 0, zero_eq 0, IntegralIn.trivObj⟩
  have count := aux38 (p := 2) 0 c z ∞
  simp only [c, MetricCone.smul_zero_eq_zero, zero_eq, nrm_zero_eq_zero, DefEqEq.eq518 _ _ _ c rfl, zero_eq_frobLimit, nrm_zero_eq_nrm 2 _ _ ∞, frobLimit_mapPt_invFun_zero,
    invFunEqGtElimInfty, three] at count
  simpa using count
end Two

end NSAddEq
end CoreLib.ModP
