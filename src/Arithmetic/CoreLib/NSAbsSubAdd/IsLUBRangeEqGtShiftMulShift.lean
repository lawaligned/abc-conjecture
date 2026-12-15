module

public import Arithmetic.CoreLib.PosPath.DistShiftPowEq
import Arithmetic.CoreLib.NSAbsSubAdd.TendstoEqGtIntegralZeroSubMul
import Arithmetic.CoreLib.NSAbsSubAdd.DistPowLe
import Arithmetic.CoreLib.NSAbsSubAdd.RelTermLeAbs

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib.NSAbsSubAdd
open PosPath ShiftLattice ModularVal
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem tendsto_eq_gt_spread2 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => spread (J n) M) atTop (𝓝 0) := by
  have h6 : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => zero_le_rel ..) (fun _ => rel_le_rel_add4 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', x2, val'⟩ := isLUB3 supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact le79 (lub.1 hx)⟩
  obtain rfl := lub.unique x2
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (zero_le_spread2 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, imp2, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(h6 hx).eventually_lt_const (half_pos hε)] with n hn
  rw [spread_eq_sub (le n)]
  linarith [sub_eq_rel_sub x (J n), zero_le_rel (J n) x]

variable (F G : PosPath L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem eq_gt8 : ∃ M : PosPath L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.aux20 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.monotone_eq_gt_shift2 (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shift_zero_eq] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.monotone_eq_gt_shift2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shift_zero_eq] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := isLUB3 (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.aux20 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact le79 (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := integrableOn_eq_gt_rel2 (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftLattice.shift r).monotone (lub.1 (mem_range_self s)))

private theorem dist_pow_le_one {M : PosPath L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : PosPath L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have le24 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos fn130 start stop sum using fun n : ℕ =>
    add5 (continuous_eq_gt_dist F G H τ) (continuous_field2 F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => spread (fn196 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_eq_gt_spread2 (range_nonempty _) hM (fun n => le73 F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => zero_le_rel ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [le24.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n field35 one
    obtain ⟨j, hj, imp2⟩ := abs_sub_add_mul (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (rel_le_rel3 _ (term_add_mul_le F G τ _ _ hj)).trans ((rel_term_le_abs F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (imp2.trans (fn130 n)) zero_le56
  have bound := ((tendsto_eq_gt12 F G H τ).comp le24).add small
  refine le_of_forall_pos_le_add fun ε hε => dist_pow_le lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (dist_pow_le_dist_term_pow_add F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem isLUB_range_eq_gt_shift_mul_shift : ∃ M : PosPath L,
    IsLUB (range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (eq_gt8 F G hτ).imp fun _ hM => ⟨hM, dist_pow_le_one F G hτ hM⟩

end CoreLib.NSAbsSubAdd
