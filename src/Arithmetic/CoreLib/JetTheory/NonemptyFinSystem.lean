module

public import Arithmetic.CoreLib.JetTheory.MonOneAddDiv
import Arithmetic.CoreLib.JetTheory.AuxLeLiftAuxAbs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_monOne_eq_mon (j s : B → ℕ) :
    Fintype.card (MonOneAddDiv p j s) = {I : Jet.Mon (oneAddOne j) | ∀ β, Jet.pdeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem zero_lt_card_monOne2 (j s : B → ℕ) : 0 < Fintype.card (MonOneAddDiv p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [Jet.pdeg]⟩⟩

theorem nonempty_finSystem6 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FinSystem.{0} (Fpbar p)) (w : Zero3 M j c), Nonempty (FinSystemZeroFpbar w s η) := by
  obtain ⟨s, h6⟩ := mon_oneAdd_abs_pdeg p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_monOne_eq_mon j s, ← card_monOne_eq_mon j fun β => s β + c * p ^ j β] at h6
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (MonOneAddDiv p j s) := Nat.cast_pos.2 (zero_lt_card_monOne2 j s)
  obtain ⟨C⟩ := permute_eq5 w s
  obtain ⟨Z⟩ : Nonempty (NSFinSystemZero.FinSystemZeroRep C.𝕄 (Fintype.card (MonOneAddDiv p j s) : ℝ)⁻¹) :=
    NSFinSystemZero.nonempty_finSystem3 C.𝕄 (Fintype.card (MonOneAddDiv p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (zero_lt_card_monOne2 j s).ne'))
  obtain ⟨a, ha⟩ := NSFinSystemZero.repOne C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.lift_eq_lift, lift_top := Z.lift_top_eq_top
            dimOfLeDimOf S := ?_, dimOfLe S := ?_, auxLeLiftAuxAbs := ha.auxLeLiftAuxAbs bound, field69 := ha.field69 bound, move := ha.move }⟩
  ·
    let incl : MonOneAddDiv p j s → MonOneAddDiv p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.dimOf_le_dimOf_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ dimOf S := ENNReal.toReal_nonneg
    refine (Z.dimOf_lift_le_dimOf (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 h6) nonneg

end CoreLib.JetTheory.TransferProp
