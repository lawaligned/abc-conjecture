module

public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
public import Arithmetic.CoreLib.Networks.BoolAbbrevFinset
import Arithmetic.CoreLib.Networks.RescaleByEqRescaleByMul
import Arithmetic.CoreLib.Networks.NormZeroPlaneNorm
import Arithmetic.CoreLib.Networks.EqSumEqMulTheorem

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqSumEq

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def eqAbsInlEq : Network where
  V := BoolAbbrevFinset E
  X _ := StructVariableDef ρ κ I j
  T := eq21 s I E j
  y := absInlFalse6 E j L
  wt := absInlFalse5 s I E j
  field7 := -(L * fn83 I j)

def eqGtEqEq (E : κ → Finset ℝ) : Network :=
  eqGt20 L (fun _ : ρ => LabelledNetwork.eqEq8 (CMFieldProperties I j)) (fun i => (eqOptionEqRecCMFieldProperties I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem eqSum_eqAbs_cMFieldProperties_eq : EqSumEqMulTheorem (eqAbsInlEq s I E j L) (fun p : ρ × κ × CMFieldProperties I j =>
    absInlFalse4 s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [eqAbsInlEq, eq21, Fintype.sum_prod_type, zero_eq_mul3]

private theorem eqAbs_absInl_eq_sub (r i ω) :
    (eqAbsInlEq s I E j L).fn149 (absInlFalse4 s I E j r i ω) = s.β i - logRatioDivMul (s.x i) I j - L * fn83 I j := by
  refine congrArg (· + -(L * fn83 I j)) (Fintype.sum_eq_single (α := BoolAbbrevFinset E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def recEqEqEq (p : ρ × κ × CMFieldProperties I j) : ∀ v, (eqGtEqEq s I j L fun _ => E).X v :=
  Sum.rec (LabelledNetwork.eqEq (fun _ : ρ => LabelledNetwork.eqEq8 (CMFieldProperties I j)) p.1 fun _ => p.2.2)
    (LabelledNetwork.eqEq (fun i => (eqOptionEqRecCMFieldProperties I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.fn225 (s.x p.2.1 e)))

variable {s I E j L} in
private theorem recEq_inl_some_eq (r i ω) : recEqEqEq s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  LabelledNetwork.eqEq_some_eq_some (a := fun _ : ρ => LabelledNetwork.eqEq8 (CMFieldProperties I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem recEq_inr_some_none (r i ω) : recEqEqEq s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  LabelledNetwork.eqEq_some_eq_some (a := fun i => (eqOptionEqRecCMFieldProperties I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem recEq_inr_some_eq (r i ω) (e : E) :
    recEqEqEq s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.fn225 (s.x i e)) :=
  LabelledNetwork.eqEq_some_eq_some (a := fun i => (eqOptionEqRecCMFieldProperties I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem recEq_inr_some_eq_none (r ω) {i c} (h : c ≠ i) (l) :
    recEqEqEq s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  LabelledNetwork.eqEq_some_eq_none (a := fun i => (eqOptionEqRecCMFieldProperties I j (s.x i) E).up (s.β i)) _ h l

private theorem eq373 {A : Type} {e : LabelledNetwork A} {ψ} (h : NSEq4.OneEqOneZeroNe e ψ) (ω x) : e.T ω x = fn126 (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [eq_one11 hx, hx, h.one]
  · rw [eq_zero85 hx, h.zero ω x hx]

private theorem eqSum_eqGt_eq_gt_recEq_eq_gt :
    EqSumEqMulTheorem (eqGtEqEq s I j L fun _ => E) (recEqEqEq s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  eqSum_eqGt_eq_gt_rec_eqEq_one L (fun _ => eq373 (NSEq4.OneEqOneZeroNe.eqEq8 _))
    (fun i => eq373 ((NSEq4.oneEq_eqOption_eq_gt_rec_eq_gt I j (s.x i) E).up (s.β i))) _

private theorem eqGt_eq_gt_recEq (p) : (eqGtEqEq s I j L fun _ => E).fn149 (recEqEqEq s I E j L p) =
    s.β p.2.1 - logRatioDivMul (s.x p.2.1) I j - L * fn83 I j := by
  refine (eqGt_eq_add_eq ..).trans (congrArg (· - L * fn83 I j) ?_)
  refine (congrArg₂ (· + ·) (LabelledNetwork.eqEq_eq2 _) (LabelledNetwork.eqEq_eq2 _)).trans ?_
  simp [LabelledNetwork.fn149, LabelledNetwork.eqEq8, LabelledNetwork.up, eqOptionEqRecCMFieldProperties, sub_eq_neg_add]

private theorem eqGt_eq_gt_eqAbs : (eqGtEqEq s I j L fun _ => E).Eq16 (eqAbsInlEq s I E j L) := by
  refine (eqSum_eqGt_eq_gt_recEq_eq_gt s I E j L).aux23 (eqSum_eqAbs_cMFieldProperties_eq s I E j L) ?_ fun p =>
    ((eqGt_eq_gt_recEq ..).trans (eqAbs_absInl_eq_sub ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := CMFieldProperties.injective_bot_cMFieldProperties_imp ht.2
    rfl
  have source (hl : (eqGtEqEq s I j L fun _ => E).y (.inr l) = 0) :
      recEqEqEq s I E j L (r, i, ω) (.inr l) = recEqEqEq s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := CMFieldProperties.injective_bot_cMFieldProperties_imp ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (recEq_inr_some_eq ..).trans ((congrArg some he.2).trans (recEq_inr_some_eq ..).symm)
    · exact (recEq_inr_some_eq_none _ _ hc _).trans (recEq_inr_some_eq_none _ _ hc _).symm

private theorem eqAbs_eqGt_eq_gt : (eqAbsInlEq s I E j L).Eq16 ((eqGtEqEq s I j L fun _ => E).eq60 (M := κ) (.inr none) id
    fun e : E => !₂[e * logRatio j, 0]) := by
  refine (eqSum_eqAbs_cMFieldProperties_eq s I E j L).aux23 ((eqSum_eqGt_eq_gt_recEq_eq_gt s I E j L).eq60 _ _ _) ?_ fun p =>
    ((eqAbs_absInl_eq_sub ..).trans ((Network.eq395 ..).trans (eqGt_eq_gt_recEq ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((recEq_inr_some_none ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (recEq_inr_some_none ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((recEq_inl_some_eq ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (recEq_inl_some_eq ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((recEq_inr_some_eq ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (recEq_inr_some_eq ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem eqGt_eq_gt_existsMem (hE : ∀ i, MemZeroLt (s.x i) E) :
    (eqGtEqEq s I j L fun i => existsMemZeroFilter (s.x i)).ex F L ≤ (eqAbsInlEq s I E j L).ex F L :=
  ((eqGt38 (fun _ => LabelledNetwork.Eq16.aux37 _) (fun i => (eqOption (existsMem_subset (hE i))).up le_rfl) _).trans
    (eqGt_eq_gt_eqAbs s I E j L)).le257 F hL

theorem eqAbs_le_eqGt_eq (hx : ∀ i, (s.x i).IsTame) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * logRatio j ≤ R) :
    (eqAbsInlEq s I E j L).ex F L ≤ (eqGtEqEq s I j L fun i => existsMemZeroFilter (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e x2 x3 using fun i => eqOption_existsFintype_and_existsFintype (I := I) (hx i) (memZero_existsMem (hx i)) hE hR
  have h₁ := Network.le_mul_exp_mul F (M := κ) (eqGtEqEq s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * logRatio j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((NSEq4.norm_zero_plane_norm _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (NSEq4.zero_lt_logRatio j))).trans_le (hR e e.2)))) hL
  have h₂ := eqGt_le_eqGt_mul F (s := L) hL h0 (fun _ : ρ => (LabelledNetwork.Eq16.aux37 (LabelledNetwork.eqEq8 (CMFieldProperties I j))).existsFintype6 R)
    (fun i => (x2 i).up (s.β i)) (s.v.map (↑))
  have h₃ := eqGt_le_eqGt8 F (s := L) hL (fun _ : ρ => (LabelledNetwork.Eq16.aux37 (LabelledNetwork.eqEq8 (CMFieldProperties I j))).existsFintype5)
    (fun i => (x3 i).up (s.β i)) (s.v.map (↑))
  refine ((eqAbs_eqGt_eq_gt s I E j L).le257 F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem eqGt_eq_gt_existsMem_eq_eqGt_one (hF : F.Pred35) (hx : ∀ i, (s.x i).IsTame) :
    (eqGtEqEq s I j L fun i => existsMemZeroFilter (s.x i)).ex F L =
      (eqGt20 1 (fun _ : ρ => (eqOptionExistsMemAbbrev I j VarPath.trivObj).up (-0))
        (fun i => (eqOptionExistsMemAbbrev I j (aux48 (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [eqGtEqEq, ← eqGt_mul_eq_gt F hF ht, one_div_mul_cancel hL.ne']
  simp only [NSAuxEq.rescaleBy_eq_rescaleBy_mul2]
  have h6 (e : LabelledNetwork (CMFieldProperties I j)) : e.up (-0) = e := by simp [LabelledNetwork.up]
  rw [h6]
  exact Network.eq236 F 1
    (eqGt38 (fun _ => (LabelledNetwork.rescaleBy_eqvEq2 _).1.trans eqOption_trivObj_eqvEq.2) (fun i => (eqOption_aux_eqv_eqOption_rescaleBy (hx i) ht.le).2.up le_rfl) _)
    (eqGt38 (fun _ => eqOption_trivObj_eqvEq.1.trans (LabelledNetwork.rescaleBy_eqvEq2 _).2) (fun i => (eqOption_aux_eqv_eqOption_rescaleBy (hx i) ht.le).1.up le_rfl) _)

end CoreLib.Networks.NSEqSumEq
