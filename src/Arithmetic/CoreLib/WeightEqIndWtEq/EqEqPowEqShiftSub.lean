module

public import Arithmetic.CoreLib.WeightEqIndWtEq.LimEqLim
public import Arithmetic.CoreLib.WeightEqIndWtEq.ShiftSubTheorem

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.WeightEqIndWtEq
open LatticeSystem LatticeSystem.Sub
universe u
variable {R : Type} [CommRing R] {N : SubUnitFintype.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def eqEq16 (q : ℕ) : N.toLatticeSystem.Sub Unit := N.shiftSubOne q Unit

theorem antitone_eqEq : Antitone (eqEq16 N) := fun _ _ h => antitone_eq_gt_shiftSub (Nat.cast_le.2 h)

@[simp] theorem eqEq_pow_eq_shiftSub (q : ℕ) : (eqEq16 N q).pow ι = N.shiftSubOne q ι := shiftSub_unit_pow_eq q

def TendstoAtTop (B : N.toLatticeSystem.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shiftSubOne q ι) B) atTop (𝓝 0)

theorem tendstoAt (h : N.Struct8) {B : N.toLatticeSystem.Sub ι} (hB : B ∈ N.L ι) : TendstoAtTop B :=
  LatticeSystemRelFintypeSubImp.Eq7.aux244 ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem TendstoAtTop.pullback {B : N.toLatticeSystem.Sub κ} (hB : TendstoAtTop B) (t : Matrix κ ι R) : TendstoAtTop (B.pullback t) :=
  LatticeSystemRelFintypeSubImp.Eq7.aux244 hB (.of_forall fun q => by
    rw [← N.rel_map_eq_rel_pullback]
    exact N.rel_le_rel7 (shiftSub_map_le_shiftSub t q) B)

theorem TendstoAtTop.imp2 {B : N.toLatticeSystem.Sub ι} (hB : TendstoAtTop B) : N.Eq7 atTop (fun q : ℕ => B ⊔ N.shiftSubOne q ι) fun _ => B :=
  (LatticeSystemRelFintypeSubImp.Eq7.aux217 (.of_forall fun _ => le_rfl)).aux214 hB

variable (r : Struct41 N.toLatticeSystemRelFintypeSubImp (eqEq16 N)) {A B : N.toLatticeSystem.Sub ι} {C : N.toLatticeSystem.Sub κ}

def eqEq (A : N.toLatticeSystem.Sub ι) : r.N.toLatticeSystem.Sub ι := r.lim fun _ => A

theorem eqEq_bot_sub_eq : eqEq r (⊥ : N.toLatticeSystem.Sub ι) = ⊥ := r.bot ι

theorem eqEq_eq_eqEq2 (A B : N.toLatticeSystem.Sub ι) : eqEq r (A ⊔ B) = eqEq r A ⊔ eqEq r B := r.sup antitone_const antitone_const

theorem eqEq_map_eq_eqEq_map (t : Matrix κ ι R) (A : N.toLatticeSystem.Sub ι) : eqEq r (A.map t) = (eqEq r A).map t := r.map t antitone_const

theorem eqEq_le_eqEq3 (h : A ≤ B) : eqEq r A ≤ eqEq r B := r.mono antitone_const antitone_const fun _ => h

theorem eqEq_pow_eq_eqEq (U : N.toLatticeSystem.Sub Unit) : eqEq r (U.pow ι) = (eqEq r U).pow ι := by
  rw [pow_eq_sup_eq_gt_map_eqOne, pow_eq_sup_eq_gt_map_eqOne, Finset.apply_sup_eq_sup_comp (eqEq r) (eqEq_eq_eqEq2 r) (eqEq_bot_sub_eq r)]
  exact Finset.sup_congr rfl fun j _ => eqEq_map_eq_eqEq_map r _ U

theorem eqEq_oplus_eq_eqEq (A : N.toLatticeSystem.Sub ι) (C : N.toLatticeSystem.Sub κ) : eqEq r (A.oplus C) = (eqEq r A).oplus (eqEq r C) := by
  classical
  rw [oplus_eq_map_fromRows, oplus_eq_map_fromRows, eqEq_eq_eqEq2, eqEq_map_eq_eqEq_map, eqEq_map_eq_eqEq_map]

theorem antiAntitone_eqEq_eq_gt_eqEq_pow (A : N.toLatticeSystem.Sub ι) : AntiAntitonePow (eqEq16 N) fun q => A ⊔ (eqEq16 N q).pow ι :=
  antiAntitone_eq_gt_pow antitone_eqEq antitone_const

theorem eqEq_eq_lim_eq (A : N.toLatticeSystem.Sub ι) : eqEq r A = r.lim fun q => A ⊔ (eqEq16 N q).pow ι :=
  (r.eq_pow_eq antitone_eqEq antitone_const).symm

theorem rel_eqEq_eq_rel (A : N.toLatticeSystem.Sub ι) (hB : TendstoAtTop B) : r.N.rel (eqEq r A) (eqEq r B) = N.rel A B := by
  rw [eqEq, eqEq, r.rel antitone_const antitone_const, fn115]
  simp only [iInf_const, eqEq_pow_eq_shiftSub]
  refine le_antisymm (iSup_le fun q => N.rel_le_rel3 A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.shiftSubOne q ι)) hB.imp2
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.rel_le_rel_add_rel A (B ⊔ N.shiftSubOne q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shiftSubOne q ι)) q) le_rfl)

theorem eqEq_le_eqEq_iff (hB : TendstoAtTop B) : eqEq r A ≤ eqEq r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((rel_eqEq_eq_rel r A hB).symm.trans (r.N.rel2 h)), eqEq_le_eqEq3 r⟩

theorem eqEq_eq_eqEq9 (hA : TendstoAtTop A) (hB : TendstoAtTop B) : eqEq r (A ⊓ B) = eqEq r A ⊓ eqEq r B := by
  refine le_antisymm (le_inf (eqEq_le_eqEq3 r inf_le_left) (eqEq_le_eqEq3 r inf_le_right)) ?_
  rw [eqEq_eq_lim_eq r A, eqEq_eq_lim_eq r B, ← r.inf (antiAntitone_eqEq_eq_gt_eqEq_pow A) (antiAntitone_eqEq_eq_gt_eqEq_pow B)]
  refine r.aux142 ((antiAntitone_eqEq_eq_gt_eqEq_pow A).aux41 (antiAntitone_eqEq_eq_gt_eqEq_pow B)).anti antitone_const fun q => ?_
  simp only [eqEq_pow_eq_shiftSub]
  exact (hA.imp2.aux41 hB.imp2).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem eqEq_pullback_eq_eqEq_pullback (t : Matrix κ ι R) (hC : TendstoAtTop C) : eqEq r (C.pullback t) = (eqEq r C).pullback t := by
  refine le_antisymm (map_le_iff_le_pullback.1 ((eqEq_map_eq_eqEq_map r t _).ge.trans (eqEq_le_eqEq3 r (pullback_map_le t C)))) ?_
  rw [eqEq_eq_lim_eq r C, ← r.comap t (antiAntitone_eqEq_eq_gt_eqEq_pow C)]
  refine r.aux142 ((antiAntitone_eqEq_eq_gt_eqEq_pow C).pullback t).anti antitone_const fun q => ?_
  simp only [eqEq_pow_eq_shiftSub]
  exact LatticeSystemRelFintypeSubImp.Eq7.aux244 hC.imp2
    (.of_forall fun _ => (N.rel_le_rel3 _ le_sup_left).trans (N.rel_pullback_le_rel t _ _))

variable (h : N.Struct8)
include h

theorem eqEq_pullback_eq_eqEq2 (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    eqEq r (A ⊓ C.pullback t) = eqEq r A ⊓ (eqEq r C).pullback t := by
  rw [eqEq_eq_eqEq9 r (tendstoAt h hA) ((tendstoAt h hC).pullback t), eqEq_pullback_eq_eqEq_pullback r t (tendstoAt h hC)]

omit h in
theorem supClosed_eqEq_set_sub : SupClosed (eqEq r '' (N.L ι : Set (N.toLatticeSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, eqEq_eq_eqEq2 r A B⟩

theorem infClosed_eqEq_set_sub : InfClosed (eqEq r '' (N.L ι : Set (N.toLatticeSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, eqEq_eq_eqEq9 r (tendstoAt h hA) (tendstoAt h hB)⟩

def eqEqSetSub (ι : Type) [Fintype ι] : Sublattice (r.N.toLatticeSystem.Sub ι) :=
  ⟨eqEq r '' (N.L ι : Set (N.toLatticeSystem.Sub ι)), supClosed_eqEq_set_sub r, infClosed_eqEq_set_sub r h⟩

theorem eqEq_mem2 (hA : A ∈ N.L ι) : eqEq r A ∈ eqEqSetSub r h ι := ⟨A, hA, rfl⟩

theorem surjective_eq_gt_eqEq : Function.Surjective fun A : N.L ι => (⟨_, eqEq_mem2 r h A.2⟩ : eqEqSetSub r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def ofSurjectiveOfMapLEIffEq (ι : Type) [Fintype ι] : N.L ι ≃o eqEqSetSub r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, eqEq_mem2 r h A.2⟩ : eqEqSetSub r h ι))
    fun _ B => eqEq_le_eqEq_iff r (tendstoAt h B.2)) (surjective_eq_gt_eqEq r h)

@[simp] theorem ofSurjective_one_eq_eqEq_one (A : N.L ι) : (ofSurjectiveOfMapLEIffEq r h ι A).1 = eqEq r A.1 := rfl

def ofSurjectiveTransShift (s : ℝ) (ι : Type) [Fintype ι] : eqEqSetSub r h ι ≃o eqEqSetSub r h ι :=
  ((ofSurjectiveOfMapLEIffEq r h ι).symm.trans (N.shift s ι)).trans (ofSurjectiveOfMapLEIffEq r h ι)

theorem ofSurjective_eq_ofSurjective_shift (s : ℝ) (A : N.L ι) : ofSurjectiveTransShift r h s ι (ofSurjectiveOfMapLEIffEq r h ι A) = ofSurjectiveOfMapLEIffEq r h ι (N.shift s ι A) := by
  simp only [ofSurjectiveTransShift, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem ofSurjective_one_eq_eqEq (s : ℝ) {S : eqEqSetSub r h ι} (A : N.L ι) (e : S.1 = eqEq r A.1) :
    (ofSurjectiveTransShift r h s ι S).1 = eqEq r (N.shift s ι A).1 := by
  rw [show S = ofSurjectiveOfMapLEIffEq r h ι A from Subtype.ext e, ofSurjective_eq_ofSurjective_shift, ofSurjective_one_eq_eqEq_one]

theorem mem_eqEq3 (S : ℕ → r.N.toLatticeSystem.Sub ι) (T : r.N.toLatticeSystem.Sub ι) (hS : ∀ n, S n ∈ eqEqSetSub r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ eqEqSetSub r h ι := by
  choose a ha e using hS
  have fwd : r.N.Eq7 atTop S fun _ => T := .aux244 lim (.of_forall fun _ => le_self_add)
  have h6 : r.N.Eq7 atTop (fun _ => T) S := .aux244 lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := aux363 (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← rel_eqEq_eq_rel r _ (tendstoAt h (ha n)), ← rel_eqEq_eq_rel r _ (tendstoAt h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.rel_le_rel_add_rel _ T _) (r.N.rel_le_rel_add_rel _ T _)).trans_eq ?_
    ac_rfl
  have h8 : r.N.Eq7 atTop S fun _ => eqEq r b.1 := .aux244 hb (.of_forall fun n => by
    rw [← e, rel_eqEq_eq_rel r _ (tendstoAt h b.2)]
    exact le_self_add)
  have h9 : r.N.Eq7 atTop (fun _ => eqEq r b.1) S := .aux244 hb (.of_forall fun n => by
    rw [← e, rel_eqEq_eq_rel r _ (tendstoAt h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.le93 (h9.trans fwd)) (r.N.le93 (h6.trans h8))⟩

def norm : SubUnitFintype.{u} R where
  toLatticeSystemStrictFintypeSubRel := r.N
  o := eqEq r N.o
  L ι _ := eqEqSetSub r h ι
  mem_unit ι _ := ⟨_, N.mem_unit ι, eqEq_pow_eq_eqEq r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← eqEq_pow_eq_eqEq, rel_eqEq_eq_rel r _ (tendstoAt h hA), rel_eqEq_eq_rel r _ (tendstoAt h (N.mem_unit ι))]
    exact N.fin A hA
  field135 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.field135 t A hA B hB, eqEq_pullback_eq_eqEq2 r h t hA hB⟩
  field73 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.field73 t A hA B hB, by rw [eqEq_eq_eqEq2, eqEq_map_eq_eqEq_map]⟩
  map_mem' t s h6 := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s h6).1 A hA, eqEq_map_eq_eqEq_map r t A⟩,
      ⟨_, (N.map_mem' t s h6).2 A hA, eqEq_pullback_eq_eqEq_pullback r s (tendstoAt h hA)⟩]
  field127 := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.field127 A hA B hB, eqEq_oplus_eq_eqEq r A B⟩
  closed := mem_eqEq3 r h
  shift s ι _ := ofSurjectiveTransShift r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    rw [ofSurjective_eq_ofSurjective_shift, ofSurjective_eq_ofSurjective_shift, ofSurjective_eq_ofSurjective_shift, N.shift_add]
  fintypeRelShift s ι _ S T := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    obtain ⟨B, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective T
    simp only [ofSurjective_eq_ofSurjective_shift, ofSurjective_one_eq_eqEq_one]
    rw [rel_eqEq_eq_rel r _ (tendstoAt h B.2), rel_eqEq_eq_rel r _ (tendstoAt h (N.shift s ι B).2), N.fintypeRelShift]
  fintypeZeroLe s ι _ hs := by
    rw [ofSurjective_one_eq_eqEq r h s ⟨_, N.mem_unit ι⟩ (eqEq_pow_eq_eqEq r N.o).symm, ← eqEq_pow_eq_eqEq, rel_eqEq_eq_rel r _ (tendstoAt h (N.mem_unit ι))]
    exact ⟨eqEq_le_eqEq3 r (N.fintypeZeroLe s ι hs).1, (N.fintypeZeroLe s ι hs).2⟩
  fintypeMatrix4 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    obtain ⟨B, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h κ).surjective T
    rw [ofSurjective_one_eq_eqEq r h s ⟨_, N.field73 t A.1 A.2 B.1 B.2⟩ (by rw [eqEq_eq_eqEq2, eqEq_map_eq_eqEq_map]; rfl), N.fintypeMatrix4,
      eqEq_eq_eqEq2, eqEq_map_eq_eqEq_map, ofSurjective_eq_ofSurjective_shift, ofSurjective_eq_ofSurjective_shift, ofSurjective_one_eq_eqEq_one, ofSurjective_one_eq_eqEq_one]
  fintypeMatrix s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    obtain ⟨B, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h κ).surjective T
    rw [ofSurjective_one_eq_eqEq r h s ⟨_, N.field135 t A.1 A.2 B.1 B.2⟩ (eqEq_pullback_eq_eqEq2 r h t A.2 B.2).symm, N.fintypeMatrix,
      eqEq_pullback_eq_eqEq2 r h t (N.shift s ι A).2 (N.shift s κ B).2, ofSurjective_eq_ofSurjective_shift, ofSurjective_eq_ofSurjective_shift, ofSurjective_one_eq_eqEq_one, ofSurjective_one_eq_eqEq_one]
  fintypeDecidableEqMatrix s ι κ _ _ _ t t' x2 S := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    rw [ofSurjective_one_eq_eqEq r h s ⟨_, (N.map_mem' t t' x2).1 A.1 A.2⟩ (eqEq_map_eq_eqEq_map r t A.1).symm,
      ofSurjective_one_eq_eqEq r h s ⟨_, (N.map_mem' t t' x2).2 A.1 A.2⟩ (eqEq_pullback_eq_eqEq_pullback r t' (tendstoAt h A.2)).symm,
      (N.fintypeDecidableEqMatrix s t t' x2 A).1, (N.fintypeDecidableEqMatrix s t t' x2 A).2, eqEq_map_eq_eqEq_map,
      eqEq_pullback_eq_eqEq_pullback r t' (tendstoAt h (N.shift s ι A).2), ofSurjective_eq_ofSurjective_shift, ofSurjective_one_eq_eqEq_one]
    exact ⟨rfl, rfl⟩
  fintype2 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    obtain ⟨B, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h κ).surjective T
    rw [ofSurjective_one_eq_eqEq r h s ⟨_, N.field127 A.1 A.2 B.1 B.2⟩ (eqEq_oplus_eq_eqEq r A.1 B.1).symm, N.fintype2, eqEq_oplus_eq_eqEq,
      ofSurjective_eq_ofSurjective_shift, ofSurjective_eq_ofSurjective_shift, ofSurjective_one_eq_eqEq_one, ofSurjective_one_eq_eqEq_one]

def eqEqEq3 : N.Eq2 (norm r h) where
  e ι _ := ofSurjectiveOfMapLEIffEq r h ι
  rel _ _ A B := rel_eqEq_eq_rel r A.1 (tendstoAt h B.2)
  o _ _ := Subtype.ext (eqEq_pow_eq_eqEq r N.o)
  shift s _ _ A := (ofSurjective_eq_ofSurjective_shift r h s A).symm
  map t A _ _ := eqEq_map_eq_eqEq_map r t A.1
  field52 t A B := eqEq_pullback_eq_eqEq2 r h t A.2 B.2
  oplus A B := eqEq_oplus_eq_eqEq r A.1 B.1

end CoreLib.WeightEqIndWtEq
