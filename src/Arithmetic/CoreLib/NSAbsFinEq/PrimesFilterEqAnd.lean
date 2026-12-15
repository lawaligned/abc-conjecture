module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoComapEqFilter
public import Arithmetic.CoreLib.NSAbsFinEq.ConeActMulAction

@[expose] public section

open Filter Topology

namespace CoreLib.NSAbsFinEq
namespace UltrafilterFilterLeAtTopImp
variable {R : UltrafilterFilterLeAtTopImp} {Q Q' : (ℕ → ℕ) → Prop}

def Pred5 (R : UltrafilterFilterLeAtTopImp) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.setsEqAbs, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace Pred5

theorem mono (h : R.Pred5 Q) (imp : ∀ P, Q P → Q' P) : R.Pred5 Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem eq_gt_and (h : R.Pred5 Q) (h' : R.Pred5 Q') : R.Pred5 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem aux255 (h : ∀ P, Q P) : R.Pred5 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem of_pred_eq {p : Prop} (h : p → R.Pred5 Q) : R.Pred5 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact aux255 fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.Pred5 (Q t)) :
    R.Pred5 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact aux255 fun _ => isEmptyElim
  obtain ⟨item, field49⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, setsEqAbs, sub⟩ := R.finset_subset_window_and (fun m => A (item m)) fun m => hA _
  refine ⟨_, setsEqAbs, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := field49 t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem pred_eq_gt_mem {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.Pred5 (Q t)) :
    R.Pred5 fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem aux355 (h : R.Pred5 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.window i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.setsEqAbs ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, window, setsEqAbs, sub⟩ := R.finset_subset_window_and (fun _ => A) fun _ => hA
  refine ⟨𝒢, window, setsEqAbs, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end Pred5

theorem primes_filter_eq_and {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.comapEqGtOneDef, q p) : R.Pred5 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.comapEq_iff_setsEq_prime.1 h).and R.mem_window_one, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendsto_filter_atTop.eventually_ge_atTop 1] with i hi tendstoAtTop
  have prime : (P i).Prime := (R.aux384 hi.2 tendstoAtTop).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem pred_eq_gt_filter : R.Pred5 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i := ⟨_, R.mem_window_one, fun _ h => h⟩

theorem fin_isValid2 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) : (fn3.fin P).IsValid R := by
  have tendstoAtTop := tendsto_filter_atTop (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, tendstoAtTop] with i hi tendstoAtTop using (R.aux384 hi tendstoAtTop).1.two_le
  · filter_upwards [h, tendstoAtTop] with i hi tendstoAtTop
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [fn3.u, fn274, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.aux384 hi tendstoAtTop).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem pred_eq_gt_fin : R.Pred5 fun P => (fn3.fin P).IsValid R := pred_eq_gt_filter.mono fun _ => fin_isValid2

end UltrafilterFilterLeAtTopImp
end CoreLib.NSAbsFinEq
