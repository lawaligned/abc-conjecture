module

public import Arithmetic.CoreLib.JetTheory.MonOneAddDiv
public import Arithmetic.CoreLib.JetTheory.FinSystemZeroRep
public import Arithmetic.CoreLib.JetTheory.PrOfOnePrOfOneEqPrOfInter

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSFinSystemZero
open FinSystem LatticeSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FinSystem.{0} (Fpbar p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem field_sub_eq_field_sub_field (ξ : Jet.WittPt p B (Fpbar p)) (x x' : MonOneAddDiv p j s → M.toLatticeSystem.W) : field28 ξ (x - x') = field28 ξ x - field28 ξ x' := by
  simp only [field28, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem eq498 {x x' : MonOneAddDiv p j s → M.toLatticeSystem.W} (h : ∀ ξ : Jet.WittPt p B (Fpbar p), field28 ξ x = field28 ξ x') : x = x' :=
  sub_eq_zero.1 (eq_zero83 fun ξ => by rw [field_sub_eq_field_sub_field, h, sub_self])

theorem field_eq_gt_one (ξ : Jet.WittPt p B (Fpbar p)) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (x : MonOneAddDiv p j s → M.toLatticeSystem.W) :
    field28 ξ (fun I => f.1 (x I)) = f.1 (field28 ξ x) := by
  simp only [field28, map_sum, map_smul]

theorem unit_eq_gt_field {S : M.Sub Unit} {x : MonOneAddDiv p j s → M.toLatticeSystem.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : Jet.WittPt p B (Fpbar p)) : (fun _ : Unit => field28 ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [field28, Finset.sum_apply, Pi.smul_apply]) sum

theorem unit_eq_gt_mem {ι : Type} (G : Eq6 M ι) {H : Set ι} {x : MonOneAddDiv p j s → M.toLatticeSystem.W}
    (h : ∀ ξ : Jet.WittPt p B (Fpbar p), (fun _ : Unit => field28 ξ x) ∈ (G.aux36 H).1) (I : MonOneAddDiv p j s) :
    (fun _ : Unit => x I) ∈ (G.aux36 H).1 :=
  (mem_aux_one_iff G).2 (congrFun (eq498 fun ξ => (field_eq_gt_one ξ (G.prOf H) x).trans ((mem_aux_one_iff G).1 (h ξ))) I)
end Values

section Degree
variable (w : Zero3 M j c) {s : B → ℕ}

theorem eqGt_eq_prOf_abs_mul_pow_add (d : B → ℕ) (x : MonOneAddDiv p j s → M.toLatticeSystem.W) (I : MonOneAddDiv p j s) : eqGtSumOneComp (w.fn179 s d) x I =
    (w.G.prOf {h | ∀ β, h β * p ^ j β + s β = d β + Jet.pdeg p I.1 β}).1 (x I) := by
  classical
  rw [eqGt_eq_sum_one, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [Zero3.fn179, Matrix.diagonal_apply_eq]
  · rw [Zero3.fn179, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def mulPowAddSubPdeg (I : MonOneAddDiv p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - Jet.pdeg p I.1 β

theorem eqGt_eq_prOf_abs (d : B → ℕ) (x : MonOneAddDiv p j s → M.toLatticeSystem.W) (I : MonOneAddDiv p j s) :
    eqGtSumOneComp (w.fn179 s d) x I = (w.G.prOf {h | mulPowAddSubPdeg I h = d}).1 (x I) := by
  have statement_eq : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + Jet.pdeg p I.1 β} = {h | mulPowAddSubPdeg I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, mulPowAddSubPdeg, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [eqGt_eq_prOf_abs_mul_pow_add, statement_eq]

omit [Fintype B] [Fact p.Prime] in
theorem mul_pow_le_mulPow (I : MonOneAddDiv p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ mulPowAddSubPdeg I h β ∧ mulPowAddSubPdeg I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [mulPowAddSubPdeg]
  omega

variable {A : M.Sub (MonOneAddDiv p j s)} {r : ℝ} (Z : FinSystemZeroRep A r)

theorem rep_one_eq_eqGt (hA : ∀ d, A.oneMapEqGt (w.fn179 s d) ≤ A) :
    ∃ G : Eq6 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = eqGtSumOneComp (w.fn179 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.fn179 s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ mulPowAddSubPdeg (Finset.univ : Finset (MonOneAddDiv p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.eq290 fun y => funext fun I => by
    have zero : w.G.prOf {h | mulPowAddSubPdeg I h = d} = 0 := prOf_eq_zero3 w.G fun h hh (e : mulPowAddSubPdeg I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, eqGt_eq_prOf_abs, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.prOf ({h | mulPowAddSubPdeg I h = d} ∩ {h | mulPowAddSubPdeg I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← prOf_one_prOf_one_eq_prOf_inter, ← eqGt_eq_prOf_abs, ← eqGt_eq_prOf_abs, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.eq290 fun y => funext fun I => ?_,
    fun d d' hd => Z.eq290 fun y => funext fun I => ?_, Z.eq290 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, eqGt_eq_prOf_abs]
  · have empty : {h | mulPowAddSubPdeg I h = d} ∩ {h | mulPowAddSubPdeg I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, prOf_empty_eq_zero]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sum_mem_prOf_abs w.G (mulPowAddSubPdeg I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, eqGt_eq_prOf_abs]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : Zero3 M j c} {s : B → ℕ} (C : SubEqGt w s) {r : ℝ} (Z : FinSystemZeroRep C.𝕄 r)

structure RepOneEq (a : ImpMonImp Z.N j) : Prop where
  eqEq19 : ∀ d y, Z.rep ((a.G.π d).1 y) = eqGtSumOneComp (w.fn179 _ d) (Z.rep y)
  val : ∀ (ξ ε : Jet.WittPt p B (Fpbar p)) y,
    field28 ξ (Z.rep ((fn219 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (field28 (ξ + ε) (Z.rep y))

theorem carrierEq_rep_one_eq : ∃ T : Jet.Mon (oneAddOne j) →₀ Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    (∀ J y, Z.rep ((T J).1 y) = eqGtSumOneComp (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : Jet.WittPt p B (Fpbar p)) y,
      field28 ξ (Z.rep ((fn219 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (field28 (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.fn26 J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun tendstoAtTop => Z.eq290 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 tendstoAtTop]
    exact funext fun I => by simp [eqGt_eq_sum_one]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), fn219, Jet.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem repOne : ∃ a : ImpMonImp Z.N j, RepOneEq C Z a := by
  obtain ⟨G, hG⟩ := rep_one_eq_eqGt w Z C.field17
  obtain ⟨T, hT, val⟩ := carrierEq_rep_one_eq C Z
  refine ⟨⟨G, T, ⟨Z.eq290 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.eq290 fun y => eq498 fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((fn219 T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.eq290 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end CoreLib.JetTheory.TransferProp.NSFinSystemZero
