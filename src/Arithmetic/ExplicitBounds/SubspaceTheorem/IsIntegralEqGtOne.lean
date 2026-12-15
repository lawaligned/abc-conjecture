import Arithmetic.ExplicitBounds.SubspaceTheorem.ImpFieldNumberImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumInfiniteEqSubLog
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem ne_zero4 (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : FinsetFinAdd x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have h6 : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) h6

omit [NumberField K] in
private theorem eqZero_fin_eq_gt (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : FinsetFinAdd x) (r : Fin (n + 1)) :
    eqZeroOrEqSucc n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : eqZeroOrEqSucc (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [eqZeroOrEqSucc, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (ne_zero4 hn hx 0)
  | succ k =>
    have e : eqZeroOrEqSucc (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [eqZeroOrEqSucc, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact ne_zero4 hn hx _

private theorem isIntegral_eq_gt_one :
    IsIntegralAndLe (fun r j => ((1 : ℕ) : K) * eqZeroOrEqSucc (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight2 (eqZeroOrEqSucc (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold eqZeroOrEqSucc
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem impField8 : ImpFieldNumberImp2 := by
  intro G C₃ C₇ x2 hMin hMk x3 hSP x4 hSub n d t hn K _ _ hd x hs h6 hA T x5 x6 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    ne_zero4 hn h6 (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases exists_ne_zero_and_eq_zero_or G C₃ C₇ (fun _ _ _ => 0) x2 hMin hMk x3 hSP x4 hn hd
      (eqZeroOrEqSucc n) (fun _ => 1) (fun _ => Nat.one_pos) isIntegral_eq_gt_one (fun _ => by simp)
      T x5 x6 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (eqZero_fin_eq_gt hn hs h6 r)
  · exact absurd h6 (hSub n K U hU x hs hyU)
  · exact h

end ExplicitBounds2.SubspaceTheorem2
