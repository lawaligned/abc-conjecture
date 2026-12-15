module

public import Arithmetic.CoreLib.JetTheory.MonOneAddDiv
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSActOn
open FinSystem LatticeSystem

section SysAction
variable {K : Type} [Field K] {M : FinSystem.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def defActOnCarrierEq : carrierEqAbs6 b a →ₐ[K] (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem' := (theoremFintype_carrierEq_sub_unit h).choose

open Classical in
def actOn (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem' := if hf : f ∈ carrierEqAbs6 b a then defActOnCarrierEq h ⟨f, hf⟩ else 0

variable {h} {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem actOn_eq_defAct (hf : f ∈ carrierEqAbs6 b a) : actOn h f = defActOnCarrierEq h ⟨f, hf⟩ := dite_eq_left hf

theorem actOn_one_matrix_eq2 : actOn h 1 = 1 := (actOn_eq_defAct (one_mem _)).trans (map_one (defActOnCarrierEq h))

theorem actOn_zero_eq_zero : actOn h 0 = 0 := (actOn_eq_defAct (zero_mem _)).trans (map_zero (defActOnCarrierEq h))

theorem actOn_mul_eq_actOn2 (hf : f ∈ carrierEqAbs6 b a) (hg : g ∈ carrierEqAbs6 b a) : actOn h (f * g) = actOn h f * actOn h g := by
  rw [actOn_eq_defAct hf, actOn_eq_defAct hg, actOn_eq_defAct (mul_mem hf hg), ← map_mul]
  rfl

theorem actOn_add_eq_actOn_add_actOn (hf : f ∈ carrierEqAbs6 b a) (hg : g ∈ carrierEqAbs6 b a) : actOn h (f + g) = actOn h f + actOn h g := by
  rw [actOn_eq_defAct hf, actOn_eq_defAct hg, actOn_eq_defAct (add_mem hf hg), ← map_add]
  rfl

theorem smul_eq_smul40 (r : K) (hf : f ∈ carrierEqAbs6 b a) : actOn h (r • f) = r • actOn h f := by
  rw [actOn_eq_defAct hf, actOn_eq_defAct (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl

theorem actOn_sum_mem_eq_sum_mem_actOn {ι : Type} (s : Finset ι) {F : ι → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hF : ∀ i ∈ s, F i ∈ carrierEqAbs6 b a) :
    actOn h (∑ i ∈ s, F i) = ∑ i ∈ s, actOn h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using actOn_zero_eq_zero
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ carrierEqAbs6 b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, actOn_add_eq_actOn_add_actOn (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem eqPullback_unit_mapEnd_actOn (hf : f ∈ carrierEqAbs6 b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (eqPullbackSelMat h Unit S).mapEnd (actOn h f) = eqPullbackSelMat h Unit (S.mapEnd f) := by
  rw [actOn_eq_defAct hf]
  exact (theoremFintype_carrierEq_sub_unit h).choose_spec.1 ⟨f, hf⟩ S hS

def actOnOneActOn (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (hu : u.1 ∈ carrierEqAbs6 b a) (hu' : u⁻¹.1 ∈ carrierEqAbs6 b a) :
    (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ :=
  Units.mk (actOn h u.1) (actOn h u⁻¹.1) (by rw [← actOn_mul_eq_actOn2 hu hu', Units.mul_inv, actOn_one_matrix_eq2])
    (by rw [← actOn_mul_eq_actOn2 hu' hu, Units.inv_mul, actOn_one_matrix_eq2])

variable (h)
theorem unit_le_unit {S T : M.Sub Unit} : eqPullbackSelMat h Unit S ≤ eqPullbackSelMat h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [eqPullback_le_eqPullback_iff, Sub.pow_unit_eq2, Sub.pow_unit_eq2]

theorem top_unit_top_eq_top : eqPullbackSelMat h Unit a = ⊤ := by
  rw [← eqPullback_top_eq_top h Unit]
  exact le_antisymm ((eqPullbackSelMat h Unit).mono le_top) ((unit_le_unit h).2 (by simp))

theorem eqPullback_unit_eq_eqPullback (S : M.Sub Unit) : eqPullbackSelMat h Unit (S ⊓ a ⊔ b) = eqPullbackSelMat h Unit S :=
  le_antisymm ((unit_le_unit h).2 inf_le_left)
    ((unit_le_unit h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem dimOf_eq_dimOf_eq_eq (S : M.Sub Unit) : dimOf (eqPullbackSelMat h Unit S) = dimOf (S ⊓ a) - dimOf (S ⊓ b) := by
  rw [dimOf_eqPullback_eq_dimOf, Sub.pow_unit_eq2, Sub.pow_unit_eq2]
end SysAction

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem mem29 {A : Type} [Ring A] [Algebra (Fpbar p) A] (T : Jet.Mon (oneAddOne j) →₀ A) (V : Submodule (Fpbar p) A)
    (h : ∀ ξ : Jet.WittPt p B (Fpbar p), fn219 T ξ ∈ V) (I : Jet.Mon (oneAddOne j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (mem_span_fpbar_range T I)

omit [Fintype B] [DecidableEq B] in
theorem sum_mem_eq_sum3 {A ι : Type} [Ring A] [Algebra (Fpbar p) A] (s : Finset ι) (T : ι → Jet.Mon (oneAddOne j) →₀ A)
    (ξ : Jet.WittPt p B (Fpbar p)) : fn219 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, fn219 (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem mapRange_actOn_eq_actOn {M : FinSystem.{0} (Fpbar p)} {b a : M.Sub Unit} (h : b ≤ a) (T : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (hT : ∀ I, T I ∈ carrierEqAbs6 b a) (ξ : Jet.WittPt p B (Fpbar p)) :
    fn219 (T.mapRange (actOn h) actOn_zero_eq_zero) ξ = actOn h (fn219 T ξ) := by
  rw [fn219, Jet.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, fn219, Jet.val, Finsupp.sum, Finsupp.sum,
    actOn_sum_mem_eq_sum_mem_actOn _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (smul_eq_smul40 _ (hT I)).symm

theorem mul_eq3 {A : Type} [Ring A] [Algebra (Fpbar p) A] {T T' : Jet.Mon (oneAddOne j) →₀ A} {x y : A}
    (h : ∀ ξ : Jet.WittPt p B (Fpbar p), x * fn219 T ξ * y = fn219 T' ξ) (I : Jet.Mon (oneAddOne j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := eq_zero106 (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [fn219, Jet.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem aux205 {M : FinSystem.{0} (Fpbar p)} {ι : Type} (G : Eq6 M ι) (F : Jet.WittPt p B (Fpbar p) → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (Q : Jet.Mon (oneAddOne j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = fn219 co ξ) :
    ∃ co : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ ξ, F ξ = fn219 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = fn219 (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [sum_mem_eq_sum3, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← mul_eq3 (fun ξ => by rw [← eq, val]) I]
end Poly

end CoreLib.JetTheory.TransferProp.NSActOn
