import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.NonemptyFinSystem
import Arithmetic.CoreLib.JetTheory.ProdMulRealAbsZero
import Arithmetic.CoreLib.JetTheory.AuxLeLiftAuxAbs

open scoped NNReal
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_monOne_eq_mon_oneAdd_abs_pdeg (j s : B → ℕ) : Fintype.card (MonOneAddDiv p j s) =
    {I : JetTheory.Jet.Mon (oneAddOne j) |
      ∀ β, JetTheory.Jet.pdeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem zero_lt_card_monOne (j s : B → ℕ) : 0 < Fintype.card (MonOneAddDiv p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [JetTheory.Jet.pdeg]⟩⟩

private theorem mapEnd_prOf_le2 {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type}
    (G : Eq6 M ι) {S : M.Sub Unit} (hS : G.Pred3 S) (H : Set ι) : S.mapEnd (G.prOf H) ≤ S := by
  classical
  unfold Eq6.prOf Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le_mapEnd f g S).trans (sup_le hf hg))
    ((Sub.mapEnd_zero_eq_bot S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.mapEnd_zero_eq_bot S).trans_le bot_le

theorem factPrime74 : FactPrimeFintype7 := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, h6⟩ := mon_oneAdd_abs_pdeg p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_monOne_eq_mon_oneAdd_abs_pdeg j s, ← card_monOne_eq_mon_oneAdd_abs_pdeg j fun β => s β + c * p ^ j β] at h6
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (MonOneAddDiv p j s) := Nat.cast_pos.2 (zero_lt_card_monOne j s)
  obtain ⟨C⟩ := permute_eq5 w s
  obtain ⟨Z⟩ : Nonempty (NSFinSystemZero.FinSystemZeroRep C.𝕄 (Fintype.card (MonOneAddDiv p j s) : ℝ)⁻¹) :=
    NSFinSystemZero.nonempty_finSystem3 C.𝕄 (Fintype.card (MonOneAddDiv p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (zero_lt_card_monOne j s).ne'))
  obtain ⟨a, ha⟩ := NSFinSystemZero.repOne C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.lift_eq_lift S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.lift_eq_lift
            lift_top := Z.lift_top_eq_top
            length := fun S => ⟨?_, ?_⟩
            field17 := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : MonOneAddDiv p j s → MonOneAddDiv p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.dimOf_le_dimOf_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ dimOf S := ENNReal.toReal_nonneg
    refine (Z.dimOf_lift_le_dimOf (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 h6) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.eqEq19, NSFinSystemZero.eqGt_eq_prOf_abs]
    exact mapEnd_prOf_le2 w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.auxLeLiftAuxAbs bound d).trans
      (mono (w.G.aux_le_aux fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.field69 bound H).trans (a.G.aux_le_aux fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.galoisConnection_mapEnd_eq_oneComap _).monotone_l (w.G.aux_le_aux fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end Arithmetic2.Assembly
