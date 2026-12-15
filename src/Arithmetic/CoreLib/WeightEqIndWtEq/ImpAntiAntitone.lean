module

public import Arithmetic.CoreLib.WeightEqIndWtEq.EqEqPowEqShiftSub

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.WeightEqIndWtEq
open LatticeSystem LatticeSystem.Sub
variable {N : SubUnitFintype.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure ImpAntiAntitone where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftSubTheorem N q ι ≤ a q

namespace ImpAntiAntitone
variable (A B : ImpAntiAntitone N ι) (C : ImpAntiAntitone N κ)

theorem antiAntitone_eqEq_eq_gt : AntiAntitonePow (eqEq16 N) fun q => (A.a q).1 := ⟨A.anti, fun q => (eqEq_pow_eq_shiftSub q).trans_le (A.ge q)⟩

def eqAntiEq (a : ℕ → N.L ι) (h : Antitone a) : ImpAntiAntitone N ι where
  a q := a q ⊔ shiftSubTheorem N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitone_eq_gt_shiftSub (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def bot_bot : ImpAntiAntitone N ι := ⟨fun q => shiftSubTheorem N q ι, fun _ _ hq => antitone_eq_gt_shiftSub (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def eqGtEqGtSup_le_sup_right (D : N.L ι) : ImpAntiAntitone N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def eqGtAnti {s : ℕ → N.toLatticeSystem.Sub ι} (hs : AntiAntitonePow (eqEq16 N) s) (mem : ∀ q, s q ∈ N.L ι) : ImpAntiAntitone N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((eqEq_pow_eq_shiftSub q).ge.trans (hs.ge q))⟩

theorem antiAntitone_eqEq_eq_gt_one_map_one (t : Matrix κ ι ℤ) : AntiAntitonePow (eqEq16 N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (map_le_map2 t (A.antiAntitone_eqEq_eq_gt.anti hq)) (C.antiAntitone_eqEq_eq_gt.anti hq),
    fun q => (C.antiAntitone_eqEq_eq_gt.ge q).trans le_sup_right⟩

def eqGtEqGtDefMatrix (t : Matrix κ ι ℤ) : ImpAntiAntitone N κ :=
  eqGtAnti (A.antiAntitone_eqEq_eq_gt_one_map_one C t) fun q => N.field73 t _ (A.a q).2 _ (C.a q).2

def fn60 (t : Matrix κ ι ℤ) : ImpAntiAntitone N ι :=
  eqGtAnti (A.antiAntitone_eqEq_eq_gt.aux41 (C.antiAntitone_eqEq_eq_gt.pullback t)) fun q => N.field135 t _ (A.a q).2 _ (C.a q).2

variable (r : Struct41 N.toLatticeSystemRelFintypeSubImp (eqEq16 N))

def eq25 : r.N.toLatticeSystem.Sub ι := r.lim fun q => (A.a q).1

theorem eqAnti_eq_lim_eq (a : ℕ → N.L ι) (h : Antitone a) : (eqAntiEq a h).eq25 r = r.lim fun q => (a q).1 := by
  rw [← r.eq_pow_eq antitone_eqEq (A := fun q => (a q).1) h]
  simp only [eqEq_pow_eq_shiftSub]
  rfl

theorem botBot_impAnti_eq_bot : (bot_bot : ImpAntiAntitone N ι).eq25 r = ⊥ := by
  rw [← r.bot, ← r.eq_pow_eq antitone_eqEq antitone_const]
  simp only [eqEq_pow_eq_shiftSub, bot_sup_eq]
  rfl

theorem eqGt_eq_eqEq_one (D : N.L ι) : (A.eqGtEqGtSup_le_sup_right D).eq25 r = A.eq25 r ⊔ eqEq r D.1 := r.sup A.antiAntitone_eqEq_eq_gt.anti antitone_const

theorem eqGt_eq_map (t : Matrix κ ι ℤ) : (A.eqGtEqGtDefMatrix C t).eq25 r = (A.eq25 r).map t ⊔ C.eq25 r := by
  rw [eq25, eq25, eq25, ← r.map t A.antiAntitone_eqEq_eq_gt.anti]
  exact r.sup (fun _ _ hq => map_le_map2 t (A.antiAntitone_eqEq_eq_gt.anti hq)) C.antiAntitone_eqEq_eq_gt.anti

theorem eq_pullback2 (t : Matrix κ ι ℤ) : (A.fn60 C t).eq25 r = A.eq25 r ⊓ (C.eq25 r).pullback t := by
  rw [eq25, eq25, eq25, ← r.comap t C.antiAntitone_eqEq_eq_gt]
  exact r.inf A.antiAntitone_eqEq_eq_gt (C.antiAntitone_eqEq_eq_gt.pullback t)

theorem antitone_eq_gt_shift (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def limEqGt (s : ℝ) : r.N.toLatticeSystem.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem limEq_le_limEq (s : ℝ) (h : A.eq25 r ≤ B.eq25 r) : A.limEqGt r s ≤ B.limEqGt r s := by
  refine r.aux142 (A.antitone_eq_gt_shift s) (B.antitone_eq_gt_shift s) fun q => ?_
  refine LatticeSystemRelFintypeSubImp.Eq7.aux244 (r.tendsto_eq_gt_rel_pow_atTop_zero A.antiAntitone_eqEq_eq_gt.anti B.antiAntitone_eqEq_eq_gt.anti h q) (.of_forall fun q' => ?_)
  rw [B.antiAntitone_eqEq_eq_gt.eq_pow_eq, ← N.fintypeRelShift s]
  exact N.rel_le_rel3 _ le_sup_left

theorem aux440 (D : N.L ι) : ∃ b ∈ N.L ι, eqEq r b = A.eq25 r ⊔ eqEq r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := and_eq3 (fun q => ((A.eqGtEqGtSup_le_sup_right D).a q).2) (A.eqGtEqGtSup_le_sup_right D).antiAntitone_eqEq_eq_gt.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← eqGt_eq_eqEq_one]
  exact le_antisymm (r.mono antitone_const (A.eqGtEqGtSup_le_sup_right D).antiAntitone_eqEq_eq_gt.anti le)
    (r.aux142 (A.eqGtEqGtSup_le_sup_right D).antiAntitone_eqEq_eq_gt.anti antitone_const fun q =>
      LatticeSystemRelFintypeSubImp.Eq7.aux244 lim (.of_forall fun _ => N.rel_le_rel3 _ le_sup_left))

theorem rel_eq_iSup_rel : r.N.rel (A.eq25 r) (B.eq25 r) = ⨆ φ : ℕ, r.N.rel (A.eq25 r) (B.eq25 r ⊔ eqEq r (N.shiftSubOne φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.rel_le_rel3 _ le_sup_left)
  rw [eq25, eq25, r.rel A.antiAntitone_eqEq_eq_gt.anti B.antiAntitone_eqEq_eq_gt.anti]
  refine iSup_mono fun q => ?_
  rw [eqEq, ← r.sup B.antiAntitone_eqEq_eq_gt.anti antitone_const,
    r.rel A.antiAntitone_eqEq_eq_gt.anti fun _ _ h => sup_le_sup_right (B.antiAntitone_eqEq_eq_gt.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.rel_le_rel3 _ ?_)
  simp only [eqEq_pow_eq_shiftSub, sup_assoc, sup_idem, le_refl]
end ImpAntiAntitone

variable (r : Struct41 N.toLatticeSystemRelFintypeSubImp (eqEq16 N))

theorem supClosed_range_impAnti_eq : SupClosed (Set.range fun A : ImpAntiAntitone N ι => A.eq25 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.eqGtEqGtDefMatrix B 1, by simp only [ImpAntiAntitone.eqGt_eq_map, Sub.map_one_matrix_eq]⟩

theorem infClosed_range_impAnti_eq : InfClosed (Set.range fun A : ImpAntiAntitone N ι => A.eq25 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.fn60 B 1, by simp only [ImpAntiAntitone.eq_pullback2, pullback_one_matrix_eq]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toLatticeSystem.Sub ι) :=
  ⟨Set.range fun A : ImpAntiAntitone N ι => A.eq25 r, supClosed_range_impAnti_eq r, infClosed_range_impAnti_eq r⟩

theorem map_mem_imC (t : Matrix κ ι ℤ) {S : r.N.toLatticeSystem.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.eqGtEqGtDefMatrix .bot_bot t, by simp only [ImpAntiAntitone.eqGt_eq_map, ImpAntiAntitone.botBot_impAnti_eq_bot, sup_bot_eq]⟩

open Classical in
def powerOf (t : ℝ) (S : r.N.toLatticeSystem.Sub ι) : r.N.toLatticeSystem.Sub ι :=
  if h : ∃ A : ImpAntiAntitone N ι, A.eq25 r = S then h.choose.limEqGt r (-t) else S

theorem powerOf_eq_limEq_sub (t : ℝ) (A : ImpAntiAntitone N ι) : powerOf r t (A.eq25 r) = A.limEqGt r (-t) := by
  have h : ∃ B : ImpAntiAntitone N ι, B.eq25 r = A.eq25 r := ⟨A, rfl⟩
  rw [powerOf, dite_eq_left h]
  exact le_antisymm (ImpAntiAntitone.limEq_le_limEq r _ h.choose_spec.le) (ImpAntiAntitone.limEq_le_limEq r _ h.choose_spec.ge)

theorem powerOf_eqEq_one_eq (t : ℝ) (A : N.L ι) : powerOf r t (eqEq r A.1) = eqEq r (N.shift (-t) ι A).1 := by
  let B : ImpAntiAntitone N ι := .eqAntiEq (fun _ => A) antitone_const
  rw [show eqEq r A.1 = B.eq25 r from (ImpAntiAntitone.eqAnti_eq_lim_eq r _ _).symm, powerOf_eq_limEq_sub]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.shiftSubOne (q - -t) ι :=
    fun q => shift_shiftSub_one_eq _ _ A
  refine le_antisymm (r.lim_le_lim (B.antitone_eq_gt_shift _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.antitone_eq_gt_shift _) fun q => le_sup_left.trans (e q).ge)
  rw [e, eqEq_pow_eq_shiftSub]
  refine sup_le_sup_left (antitone_eq_gt_shiftSub ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem powerOf_pow_eq (φ : ℝ) : powerOf r φ ((eqEq r N.o).pow ι) = eqEq r (N.shiftSubOne φ ι) := by
  rw [← eqEq_pow_eq_eqEq]
  exact powerOf_eqEq_one_eq r φ ⟨_, N.mem_unit ι⟩

theorem powerOfEq (t φ : ℝ) (A : ImpAntiAntitone N ι) :
    powerOf r t (A.eq25 r) ⊔ eqEq r (N.shiftSubOne φ ι) = powerOf r t (A.eq25 r ⊔ eqEq r (N.shiftSubOne (φ - t) ι)) := by
  rw [← shiftSub_one_eq_shiftSub (φ - t), ← ImpAntiAntitone.eqGt_eq_eqEq_one, powerOf_eq_limEq_sub, powerOf_eq_limEq_sub, ImpAntiAntitone.limEqGt, ImpAntiAntitone.limEqGt, eqEq,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.antitone_eq_gt_shift _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.eqGtEqGtSup_le_sup_right (shiftSubTheorem N (φ - t) ι)).a q = A.a q ⊔ shiftSubTheorem N (φ - t) ι from rfl, shift_shiftSub_one_eq,
    show φ - t - -t = φ by ring]

variable (h : N.Struct8)
include h

theorem aux292 (S : ℕ → r.N.toLatticeSystem.Sub ι) (hS : ∀ n, S n ∈ eqEqSetSub r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ eqEq r (N.shiftSubOne n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ eqEq r (N.shiftSubOne n ι) = S n := by
  choose a ha e using hS
  have step_sub_eq_abs : ∀ n, a n = a (n + 1) ⊔ N.shiftSubOne n ι := fun n => by
    have e' : eqEq r (a n) = eqEq r (a (n + 1) ⊔ N.shiftSubOne n ι) := by rw [eqEq_eq_eqEq2, e, e, ← step]
    exact le_antisymm
      ((eqEq_le_eqEq_iff r (tendstoAt h ((N.L ι).supClosed (ha _) (shiftSub_mem _)))).1 e'.le)
      ((eqEq_le_eqEq_iff r (tendstoAt h (ha n))).1 e'.ge)
  have tow : AntiAntitonePow (eqEq16 N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (step_sub_eq_abs q).ge,
    fun q => (eqEq_pow_eq_shiftSub q).le.trans (le_sup_right.trans (step_sub_eq_abs q).ge)⟩
  let A : ImpAntiAntitone N ι := .eqGtAnti tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← shiftSub_one_eq_shiftSub, ← ImpAntiAntitone.eqGt_eq_eqEq_one, ← e]
  refine r.lim_eq_lim (A.eqGtEqGtSup_le_sup_right _).antiAntitone_eqEq_eq_gt.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.shiftSubOne n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((eqEq_pow_eq_shiftSub n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, step_sub_eq_abs q, sup_assoc, sup_eq_right.2 (antitone_eq_gt_shiftSub (Nat.cast_le.2 hq))]

def fn182 : Closed2 where
  toSubUnitFintype := norm r h
  C ι _ := imC r ι
  fintypeLe ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.eqAntiEq (fun _ => ⟨A, hA⟩) antitone_const, ImpAntiAntitone.eqAnti_eq_lim_eq r _ _⟩
  bot_mem' ι _ := ⟨.bot_bot, ImpAntiAntitone.botBot_impAnti_eq_bot r⟩
  fintypeMatrixMemMapMem t _ := map_mem_imC r t
  field52 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.fn60 B t, A.eq_pullback2 B r t⟩
  fintypeMemOplus S hS T hT := by
    classical
    rw [oplus_eq_map_fromRows]
    exact (imC r _).supClosed (map_mem_imC r _ hS) (map_mem_imC r _ hT)
  powerOf t _ _ := powerOf r t
  fintypeMemPowerOf t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.eqAntiEq _ (A.antitone_eq_gt_shift (-t)), (ImpAntiAntitone.eqAnti_eq_lim_eq r _ _).trans (powerOf_eq_limEq_sub r t A).symm⟩
  fintypePowerOfOne t ι _ S := by
    obtain ⟨A, rfl⟩ := (ofSurjectiveOfMapLEIffEq r h ι).surjective S
    exact (powerOf_eqEq_one_eq r t A).trans (ofSurjective_one_eq_eqEq r h (-t) A rfl).symm
  zeroLeImpFintypeMem t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (powerOf_eq_limEq_sub r t A).trans_le (r.mono (A.antitone_eq_gt_shift _) A.antiAntitone_eqEq_eq_gt.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shift_zero_eq] at this
  powerOfEq t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (powerOf_pow_eq r φ)).trans ((powerOfEq r t φ A).trans (congrArg (fun X => powerOf r t (_ ⊔ X)) (powerOf_pow_eq r _).symm))
  fintypeMemPowerOfPowMem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.aux440 r (shiftSubTheorem N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (powerOf_pow_eq r φ).symm)⟩
  field63 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel_eq_iSup_rel B r).trans (iSup_congr fun φ => ?_)
    rw [← powerOf_pow_eq, ← r.N.rel_eq_rel8, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := aux292 r h S hS fun n => (step n).trans (congrArg _ (powerOf_pow_eq r n))
    exact ⟨T, hT, fun n => (congrArg _ (powerOf_pow_eq r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← rel_eqEq_eq_rel r A (tendstoAt h (shiftSub_mem _)), ← rel_eqEq_eq_rel r _ (tendstoAt h hA), ← powerOf_pow_eq, ← powerOf_pow_eq]
    rfl

end CoreLib.WeightEqIndWtEq
