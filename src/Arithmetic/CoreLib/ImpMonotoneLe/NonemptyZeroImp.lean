module

public import Arithmetic.CoreLib.SubUnitFintype.ShiftSubOne
import Arithmetic.CoreLib.NSPred.RelEqGtSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace ImpMonotoneLe
variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T)

theorem zero_le43 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  NSPred12.zero_le43 τ φ v l

theorem nonempty_zeroImp2 : Nonempty τ.ZeroImpSub := by
  classical
  choose M U mono level using fun p : Finset T × ℕ => NSPred12.rel_eq_gt_sub τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := FinSystem.fintype_surjective_app_and 𝒰 (fun p => (M p).toLatticeSystemRelFintypeSubImp)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (LatticeSystem.iInfOneComap fun p => U p l),
    fun l l' h => ψ.mono (LatticeSystem.iInf_le_iInf_iff.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← NSPred12.app_eq_gt_app, ← ψ.app_pow_eq_app, NSPred12.eq_gt_iInf_eq, NSPred12.iInf_pow_eq_iInf]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end ImpMonotoneLe

end CoreLib
