import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.NrmPowEqNrm

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone Convexity

namespace FactPrimeNeZeroModPSystemLam

variable {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n : ℕ} {lam η : ℝ}

theorem isClosedConvex_abs_dist_le (S : Struct63 field54 n lam η) (r : field54.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.fn271 y) ≤ e) : IsClosedConvex {v : S.W.M.F | dist r (S.fn271 v) ≤ e} := by
  have iso : Isometry S.fn271 := FinSystem.isometry4 S.φ S.dimOf
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [geodPt_eq_geodPt iso a b ht]
  have cn := dist_geodPt_pow_le_one_sub_mul (S.fn271 a) (S.fn271 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (geodPt (S.fn271 a) (S.fn271 b) t) ^ 2 ≤ e ^ 2 := by
    have field77 := pow_le_pow_left₀ dist_nonneg ha 2
    have field80 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.fn271 a) (S.fn271 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end FactPrimeNeZeroModPSystemLam

theorem factPrime75 : FactPrimeNeZeroModPSystemLam := by
  intro p _ _ field54 n lam η e Γ Δ S Z T y r eqGt5 hT hy h
  obtain ⟨I, hI⟩ := eqGt5
  obtain ⟨J, tendstoAtTop⟩ := hT
  have one : dist r (S.fn271 y) ≤ e := by simpa using h 1 rfl
  exact NSPred10.condProj_mem (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.supportedIn5 tendstoAtTop).mono Finset.subset_union_right)
    (FactPrimeNeZeroModPSystemLam.isClosedConvex_abs_dist_le S r one) fun g _ hg _ _ => h g hg

end Arithmetic2.E.NSIsUniformP
