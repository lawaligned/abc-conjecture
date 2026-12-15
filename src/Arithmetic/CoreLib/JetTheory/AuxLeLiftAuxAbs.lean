module

public import Arithmetic.CoreLib.JetTheory.RepOneEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSFinSystemZero
open FinSystem LatticeSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FinSystem.{0} (Fpbar p)} {c : ℕ}
  {w : Zero3 M j c} {s : B → ℕ} {C : SubEqGt w s} {r : ℝ} {Z : FinSystemZeroRep C.𝕄 r} {a : ImpMonImp Z.N j}

namespace RepOneEq
variable (ha : RepOneEq C Z a)
include ha

theorem mem29 {d : B → ℕ} {y : Z.N.toLatticeSystem.W} (hy : (fun _ : Unit => y) ∈ (a.G.aux36 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.aux36 {h | mulPowAddSubPdeg I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [mem_aux_one_iff, a.G.prOf_eq] at hy
  rw [← fixed, ha.eqEq19, eqGt_eq_prOf_abs]
  exact unit_eq_gt_prOf _ _ _

theorem auxLeLiftAuxAbs {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.aux36 {d} ≤ Z.lift (w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.aux_le_aux ?_ (ha.mem29 hy I)
  rintro h rfl - β
  exact ⟨(mul_pow_le_mulPow I h β).1, (mul_pow_le_mulPow I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem field69 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.aux36 H) ≤
    a.G.aux36 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine unit_eq_gt_mem_aux_one a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | mulPowAddSubPdeg I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(mul_pow_le_mulPow I h β).1, (mul_pow_le_mulPow I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.eqEq19, eqGt_eq_prOf_abs, ← (mem_aux_one_iff w.G).1 ((Z.mem_lift _ y).1 hy I), prOf_one_prOf_one_eq_prOf_inter, empty, prOf_empty_eq_zero, map_zero]
  rfl

theorem move (ε : Jet.WittPt p B (Fpbar p)) (d : B → ℕ) : (a.G.aux36 {d}).mapEnd (fn219 a.T ε) ≤
    Z.lift ((w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.aux_le_aux ?_ (ha.mem29 hy I)
    rintro h rfl - β
    exact (mul_pow_le_mulPow I h β).1
  have values : ∀ ξ : Jet.WittPt p B (Fpbar p),
      (fun _ : Unit => field28 ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((fn219 a.T ε).1 (y ())) I)) ∈
        (w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [field_eq_gt_one, ha.val]
    refine unit_eq_gt_one w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (unit_eq_gt_field low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.field29 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, unit_eq_gt_mem w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end RepOneEq

end CoreLib.JetTheory.TransferProp.NSFinSystemZero
