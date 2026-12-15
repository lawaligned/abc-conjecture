import Arithmetic.ExplicitBounds.Abc.Basic
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.ConstDep
import Arithmetic.CoreLib.JetTheory.OneVariableImp

noncomputable section
namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2
open MvPolynomial CoreLib.JetTheory.Jet

namespace NSEqOneEq

variable {K : Type} [Field K] {m : ℕ}

def oneDef {m : ℕ} (v : Fin 3) (w : VarT (constDep 2 (m + 1))) : VarT fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def eqOneEq2 (m : ℕ) (j : Fin 2) (v : Fin 3) : Alg K (constDep 2 (m + 1)) →ₐ[K] Alg K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (oneDef v w) else 0

theorem one_single_eq {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : WittPt p (Fin 3) S)
    (Q : Alg K (constDep 2 (m + 1))) :
    ev K (constDep 2 (m + 1)) (Pi.single j (y v) : WittPt p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (eqOneEq2 m j v Q) := by
  have h : (ev K (constDep 2 (m + 1)) (Pi.single j (y v) : WittPt p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (eqOneEq2 m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, eq_one_coeff_one, eqOneEq2, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, eq_one_coeff_one]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem eqOne_eq_monomial_one (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : Mon (constDep 2 (m + 1))) :
    eqOneEq2 (K := K) m j v (monomial I 1) ∈ wtEq p (fun _ : Fin 3 => m + 1) K 1 (wdeg p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show wdeg p 1 (0 : Mon (constDep 2 (m + 1))) = 0 from map_zero _]
    simpa using pow_mem_wtEq_dep_mul (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : Alg K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, wdeg_add_eq_wdeg_add_wdeg, NSEq30.wdeg_single_eq_mul_one_mul_varWt]
    refine mul_mem_wtEq_dep ?_ ih
    rw [eqOneEq2, aeval_X]
    split_ifs with hw
    · have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (oneDef v w) n
      have h6 : varWt p (oneDef v w) = varWt p w := rfl
      simpa [h6] using h
    · rw [zero_pow hn]
      exact zero_mem _

end NSEqOneEq
open NSEqOneEq

theorem factPrime142 : FactPrimeImpFactPrime11 := by
  classical
  intro elimEqGtInlInr x2 p _ K _ r m N G k v e g P hk hP fn94 hg
  obtain ⟨ψ, h6, x3, h8⟩ := elimEqGtInlInr p K r m v e
  obtain ⟨x4, x5⟩ := x2 p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have h9 : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have h10 : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : Alg K fun _ : AbcVars r => m + 1} {γ γ' : ℝ}, Q ∈ wtLE p _ K 1 γ → γ ≤ γ' →
      Q ∈ wtLE p _ K 1 γ' := fun h hγ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hγ
  have hI0 : ∀ I : Mon (constDep 2 (m + 1)), 0 ≤ wdeg p 1 I := fun I => zero_le36
      (fun _ => zero_le_one) I
  rw [h8 P, mul_mul _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← eq_map_ringHom ψ, one_single_eq (![0, 1, 0] v) v (relPt p K r m)]
  have h11 : D p K I P ∈ wtLE p _ K 1 N :=
    mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 (mem_wtLE_dep_sub I hP) a ha).trans (by linarith [hI0 I])
  have x6 := x4 v ((e : ℕ) + 1) N (D p K I P) hN h11
  have h14 := eqOne_eq_monomial_one (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ wdeg p 1 I
  · by_cases hIN : wdeg p 1 I ≤ N
    · have h15 : ev K _ (relPt p K r m) (eqOneEq2 m (![0, 1, 0] v) v (monomial I 1)) ∈
          relSpan p K (m + 1) k (relPt p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (relPt p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact mem_wtGE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h14 a ha).symm ▸ h1
        · refine mem_wtLE_dep_iff.2 fun a ha => ?_
          rw [mem_wtEq_dep_iff.1 h14 a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right h15)
        (mono (x3 _ _ (by positivity) x6) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra h16
        obtain ⟨a, ha⟩ := support_nonempty.2 h16
        have h2 := mem_wtLE_dep_iff.1 (mem_wtLE_dep_sub I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (sigGenPtConstDep p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (oneZeroSucc_pos m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * wdeg p 1 I ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m :=
        mem_iInf_iff_sigGen.1 fn94 I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * wdeg p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (oneZeroSucc_pos m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := NSEq30.pow_dvd hM
    have h17 : R ∈ wtLE p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine mem_wtLE_dep_iff.2 fun b hb => ?_
      have hs : Finsupp.single (oneZeroSucc_pos m) (p ^ m * G) + b ∈
          (ev K _ (sigGenPtConstDep p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := mem_wtLE_dep_iff.1 x6 _ hs
      rw [wdeg_add_eq_wdeg_add_wdeg] at h5
      linarith [zero_le36 (p := p) (dep := constDep 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (oneZeroSucc_pos m) (p ^ m * G))]
    have h18 : ev K _ (relPt p K r m) (eqOneEq2 m (![0, 1, 0] v) v (monomial I 1)) ∈
        wtLE p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      x5 1 _ zero_le_one (mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h14 a ha).le.trans h1.le)
    have hU : inclOf p (fun _ : AbcVars r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, inclOf, aeval_X]
      simp [genPt, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, h6, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mul_mem_wtLE_dep_add (x3 _ R (by positivity) h17) h18) hbound)

end ExplicitBounds2.Abc.AbcReduction
