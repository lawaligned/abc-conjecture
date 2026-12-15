import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.ActOnTheoremStruct
import Arithmetic.CoreLib.JetTheory.EqPullbackUnitMapEndActOn
import Arithmetic.CoreLib.NSAux.DimOfEqMapEndEq
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
import Arithmetic.CoreLib.FinSystem.NrmUnitEqNrm

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem CoreLib.JetTheory.TransferProp

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}

private theorem le224 (X : Struct20 p Ω j κ) {E F : Set (Def2 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.le174 hE hF h.eventuallyLE

private theorem translate_cell_le_translate_cell (X : Struct20 p Ω j κ) (P : Struct39) {E F : Set (Def2 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.interAbsZero ⊆ F) : X.translate P (X.C.cell E) ≤ X.translate P (X.C.cell F) := by
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have hK := hM.diff P.measurableSet_interAbs_set_def
  rw [NSActOn.unit_le_unit, Struct20.M, Struct20.fn272, ← X.C.measurableSetImpMeasurableSet _ _ hE hM,
    ← X.C.measurableSetImpMeasurableSet _ _ hF hM, ← X.C.measurableSetImpMeasurableSetImpCell _ _ (hF.inter hM) hK]
  refine le224 X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.interAbsZero
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_def_abs_exists [Finite B] (P : Struct39) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : Def2 B | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β} := by
  have m : Measurable (Struct20.fn24 (p := p) P D : Def2 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem eq_of_exists4 (P : Struct39) (D : ℕ) {ω : Def2 B} (hω : ω ∈ P.interAbsZero) :
    ∃ h : B → ℕ, ∀ β, Struct20.fn24 (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (Struct20.fn24 (p := p) P D ω β).toNat, fun β => ?_⟩
  have fn94 := hω.1 β
  have hx := hω.2 β
  simp only [add2] at fn94
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [fn94.2, hx.1]) hq)
  simp only [Struct20.fn24]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_mul_pow_sub (P : Struct39) (D : ℕ) {ω : Def2 B} {β : B} {h : ℕ}
    (e : Struct20.fn24 (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [Struct20.fn24, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Struct39.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem le_relDim_mul_pow_add (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ JetTheory.TransferProp.relDim p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (JetTheory.TransferProp.relDim p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [JetTheory.TransferProp.relDim, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem aux196 (P : Struct39) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Def2 B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : Struct20.fn24 (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - JetTheory.TransferProp.relDim p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ JetTheory.TransferProp.relDim p j D d β * (p : ℝ) ^ D + s :=
    le_relDim_mul_pow_add D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : JetTheory.TransferProp.relDim p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : JetTheory.TransferProp.relDim p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [JetTheory.TransferProp.relDim, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (abs_mul_pow_sub P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace FinSystemZeroFpbarLiftSub
variable {M : FinSystem.{0} (Fpbar p)} {c s : ℕ} {w : Zero3 M j c} {η : ℝ} (g : FinSystemZeroFpbarLiftSub w s η)

omit [Fintype B] in
private theorem aux452 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot_eq_bot : g.lift ⊥ = ⊥ :=
  ValLattice.eq_bot6 (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [dimOf_bot_sub_eq, mul_zero]))
end FinSystemZeroFpbarLiftSub

private theorem dimOf_translate_le_one (X : Struct20 p Ω j κ) (P : Struct39) (S : Ω.Sub Unit) : dimOf (X.translate P S) ≤ 1 := by
  have top : dimOf (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUnivEq, ← eq_dimOf, X.C.measurableSetImpCell _ .univ, X.law, probReal_univ]
  have h₁ : dimOf (S ⊓ X.M P) ≤ dimOf (⊤ : Ω.Sub Unit) := strictMono_dimOf_sub_imp.monotone le_top
  have h₂ : 0 ≤ dimOf (S ⊓ X.fn272 P) := ENNReal.toReal_nonneg
  rw [NSActOn.dimOf_eq_dimOf_eq_eq]
  linarith

private theorem mulSum_zero_eq_sum2 (T : Finset B) (ω : Def2 B) : mulSum (fn126 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [mulSum, fn126, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : Struct20 p Ω j κ} {P : Struct39} {D c s : ℕ} {η : ℝ} {w : Zero3 (X.Pred34 P) j (c + 1)}
  (g : FinSystemZeroFpbarLiftSub w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.aux36 H = X.translate P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_def_abs_sub [Finite B] (d : B → ℕ) :
    MeasurableSet (P.interAbsZero ∩ {ω : Def2 B | ∀ β, |P.y ω β - JetTheory.TransferProp.relDim p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.measurableSet_interAbs_set_def.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_def_imp).sub_const _).abs
      measurable_const

include hw

private theorem aux_le_translate_cell {H : Set (B → ℕ)} {F : Set (Def2 B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β} ∩ P.interAbsZero ⊆ F) :
    w.G.aux36 H ≤ X.translate P (X.C.cell F) :=
  (hw H).trans_le (translate_cell_le_translate_cell X P (measurableSet_def_abs_exists P D H) hF h)

private theorem aux_le_lift_translate (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.aux36 {d} ≤
      g.lift (X.translate P (X.C.cell
        (P.interAbsZero ∩ {ω | ∀ β, |P.y ω β - JetTheory.TransferProp.relDim p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.aux452 (aux_le_translate_cell hw (measurableSet_def_abs_sub d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => aux196 P hs (e β) (hh β)⟩

private theorem lift_translate_cell_le (hs : s ≤ p ^ D) (E : Set (Def2 B)) (hE : MeasurableSet E) :
    g.lift (X.translate P (X.C.cell E)) ≤
      g.a.G.aux36 {d | ∃ ω ∈ E ∩ P.interAbsZero, ∀ β, |P.y ω β - JetTheory.TransferProp.relDim p j D d β| ≤ 2} := by
  have cover : X.translate P (X.C.cell E) ≤
      w.G.aux36 {h | ∃ ω ∈ E ∩ P.interAbsZero, ∀ β, Struct20.fn24 (p := p) P D ω β = h β} := by
    rw [hw]
    refine translate_cell_le_translate_cell X P hE (measurableSet_def_abs_exists P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := eq_of_exists4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.aux452 cover).trans ((g.lift_le _).trans (g.a.G.aux_le_aux ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => aux196 P hs (e β) (hd β)⟩

private theorem relDim_le_add (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    JetTheory.TransferProp.relDim p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.interAbsZero ∩ {ω : Def2 B | ∀ β, |P.y ω β - JetTheory.TransferProp.relDim p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, imp2⟩ => ?_
    have h₁ := (abs_le.1 (imp2 β)).1
    have h₂ := (hω.1 β).1
    simp only [Struct39.y, add2] at h₁ h₂
    linarith [(hω.2 β).2]
  have := aux_le_lift_translate g hw hs d
  rw [empty, X.C.cell_empty_eq_bot, Struct20.translate, eqPullback_bot_eq_bot, FinSystemZeroFpbarLiftSub.lift_bot_eq_bot, le_bot_iff, Eq6.aux36,
    Eq6.prOf_eq, NSAux9.top_sub_unit_mapEnd_eq_bot_iff] at this
  exact hd this

private theorem aux_mapEnd_intPt_fpbar (u : WittPtFpbarImp X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translate P S).mapEnd (w.U ξ).1 = X.translate P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - JetTheory.TransferProp.relDim p j D d β)) :
    (g.a.G.aux36 {d}).mapEnd (fn219 g.a.T (JetTheory.Jet.intPt p (Fpbar p) z)) ≤
      g.lift (X.translate P (X.Y z (fn126 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (fn126 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [fn126], X.zeroEqCell, ← X.C.cellUnivEq]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [mulSum_zero_eq_sum2] using ha)
    rw [this, Struct20.translate, eqPullback_top_eq_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have hL : MeasurableSet {ω : Def2 B | a + c / (p : ℝ) ^ D ≤ mulSum (fn126 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_mulSum _ _)
  have cover : w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.translate P (X.M P ⊓ X.Y 0 (fn126 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (fn126 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.absLeAddAndZero ∩ {ω | a + c / (p : ℝ) ^ D ≤ mulSum (fn126 T) 0 ω}) := by
      rw [X.zeroEqCell]
      exact (X.C.measurableSetImpMeasurableSet _ _ hM hL).symm
    rw [cut]
    refine aux_le_translate_cell hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - JetTheory.TransferProp.relDim p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (abs_mul_pow_sub P D (e β))).2
      have h₂ : (h β : ℝ) ≤ JetTheory.TransferProp.relDim p j D d β * (p : ℝ) ^ D + s :=
        le_relDim_mul_pow_add D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ JetTheory.TransferProp.relDim p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [Struct39.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, mulSum_zero_eq_sum2]
    linarith
  refine (g.move _ d).trans (g.aux452 ((NSAux9.mapEnd_le_mapEnd _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (eqPullbackSelMat _ Unit).mono
    ((NSAux9.mapEnd_le_mapEnd _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem factPrime30 : FactPrimeImpFactPrime15 := by
  intro window trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := window p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := aux440 u P
  obtain ⟨g⟩ := hs _ w
  have field17 := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.translate P S)
      mono := g.aux452.comp (eqPullbackSelMat (X.le271 P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, Struct20.translate, eqPullback_eq_eqPullback3 _ ((Sub.pow_unit_eq2 _).trans_le h)]
      liftEqLift2 S := congrArg g.lift (NSActOn.eqPullback_unit_eq_eqPullback _ S)
      length S := by
        rw [← NSActOn.dimOf_eq_dimOf_eq_eq (X.le271 P)]
        have h₁ := g.length (X.translate P S)
        have h₂ := dimOf_translate_le_one X P S
        have h₃ : 0 ≤ dimOf (X.translate P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      field17 S hS := g.field17 _ (field17 S hS)
      top := relDim_le_add g hw hs0
      le_lift := aux_le_lift_translate g hw hs0
      lift_le := lift_translate_cell_le g hw hs0 }
    move := aux_mapEnd_intPt_fpbar g hw u hs1 hc hU }⟩

end Arithmetic2.Assembly
