module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.NSActOnOne.CarrierEqTheoremSubEqPow
public import Arithmetic.CoreLib.LatticeSystem.BotFintypeEqGtAbs
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open LatticeSystem LatticeSystem.Sub

namespace NSAboveMapUnit
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : Closed2) (ι : Type) [Fintype ι] : T.Sub ι := T.powerOf 1 (T.o.pow ι)

theorem low_mem : low T ι ∈ T.C ι := T.fintypeMemPowerOf 1 _ Closed2.mem54
theorem low_le_low_le : low T ι ≤ T.o.pow ι := T.zeroLeImpFintypeMem 1 zero_le_one _ Closed2.mem54
theorem mem_unit : T.o ∈ T.C Unit := pow_unit_eq2 T.o ▸ Closed2.mem54
theorem low_eq_powerOf_one : low T ι = (T.powerOf 1 T.o).pow ι := Closed2.powerOf_pow_eq_powerOf 1 mem_unit
theorem low_map_le_low (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_eq_powerOf_one, low_eq_powerOf_one]
  exact pow_map_le_pow t _
theorem low_eq_low_oplus : low T (ι ⊕ κ) = (low T ι).oplus (low T κ) := by
  rw [low_eq_powerOf_one, low_eq_powerOf_one, low_eq_powerOf_one, pow_eq_pow_oplus_pow]
theorem rel_low_ne {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.powerOf_mem 1 (T.mem_unit ι))).2 (T.rel_le_rel7 ho _)
theorem map_le_pow (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_le_map2 t ho).trans (pow_map_le_pow t _)
theorem oplus_le_pow {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.oplus B ≤ T.o.pow (ι ⊕ κ) := (oplus_le_oplus ho ho').trans (pow_eq_pow_oplus_pow _).ge
theorem window_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.window 1 S ∈ T.C ι := (T.C ι).sup_mem hS low_mem
theorem window2 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.window 1 S ≤ T.o.pow ι := sup_le ho low_le_low_le
theorem window_one_eq {S : T.Sub ι} (h : low T ι ≤ S) : T.window 1 S = S := sup_eq_left.2 h

structure Lift (T : Closed2) (R : Type) [CommRing R] where
  M : FinSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  dimOf : ∀ {ι} [Fintype ι] (X : M.Sub ι), FinSystem.dimOf X = T.fn262 (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (castMat R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.pullback (castMat R t)) = (above X).pullback t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem mem61 (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem low_le_low_le (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem le_pow23 (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem top_sub_eq_pow : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨Closed2.mem54, NSAboveMapUnit.low_le_low_le, le_rfl⟩
  exact le_antisymm (l.le_pow23 ⊤) (hX ▸ l.above.monotone le_top)
theorem bot_sub_eq_pow : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨low_mem, le_rfl, NSAboveMapUnit.low_le_low_le⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.low_le_low_le ⊥)
theorem eq435 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, eqGt5⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.mem61 X) (l.mem61 Y), le_sup_of_le_left (l.low_le_low_le X), sup_le (l.le_pow23 X) (l.le_pow23 Y)⟩
  refine le_antisymm (eqGt5 ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (eqGt5 ▸ le_sup_left), l.above.le_iff_le.1 (eqGt5 ▸ le_sup_right)]
theorem eq476 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, eqGt5⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.mem61 X) (l.mem61 Y), le_inf (l.low_le_low_le X) (l.low_le_low_le Y), inf_le_of_left_le (l.le_pow23 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (eqGt5 ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (eqGt5 ▸ inf_le_left), l.above.le_iff_le.1 (eqGt5 ▸ inf_le_right)]
theorem above_oplus_sub_eq (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.oplus Y : l.M.Sub (ι ⊕ κ)) = (l.above X).oplus (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), selMat R f = castMat R (selMat ℤ f) := fun f =>
    (selMat_map_eq_selMat (Int.castRingHom R) f).symm
  rw [oplus_eq_pullback_selMat, eq476, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← oplus_eq_pullback_selMat,
    inf_eq_left.2 (oplus_le_pow (l.le_pow23 X) (l.le_pow23 Y))]
theorem totalOf : l.M.totalOf = 1 := by
  rw [FinSystem.totalOf, l.dimOf, top_sub_eq_pow, Closed2.memAnd_pow_pow.2, Fintype.card_unit, Nat.cast_one]

def aux4 (l : Lift T ℤ) {N : FinSystem.{0} R} (B : FinSystem.AppFintypeSubEquivSub l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  dimOf X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.fintypeEq] using l.dimOf A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.fintypeMatrix2, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.pullback (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).pullback t ⊓ _
    rw [← B.fintypeMatrix3, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem powerOf_one_le : T.powerOf 1 T.o ≤ T.o := T.zeroLeImpFintypeMem 1 zero_le_one _ mem_unit
theorem rel_ne9 : T.rel T.o (T.powerOf 1 T.o) ≠ ∞ := by
  simpa only [low, pow_unit_eq2] using rel_low_ne (le_refl (T.o.pow Unit))

abbrev eq58 (T : Closed2) : FinSystem.{0} ℤ := T.toLatticeSystemStrictFintypeSubRel.fn148 T.o (T.powerOf 1 T.o) powerOf_one_le rel_ne9

def eqEq15 : (eq58 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (NSActOnOne.up ι).symm (LatticeSystemStrictFintypeSubRel.lift X)) fun _ _ =>
    (NSActOnOne.up ι).symm.le_iff_le.trans LatticeSystemStrictFintypeSubRel.lift_le_lift_le

theorem eqEq_eq_lift (X : (eq58 T).Sub ι) : NSActOnOne.up ι (eqEq15 X) = LatticeSystemStrictFintypeSubRel.lift X := (NSActOnOne.up ι).apply_symm_apply _
theorem eqEq_eq_eqEq8 (X Y : (eq58 T).Sub ι) : eqEq15 (X ⊓ Y) = eqEq15 X ⊓ eqEq15 Y :=
  (congrArg (NSActOnOne.up ι).symm (LatticeSystemStrictFintypeSubRel.lift_eq_lift X Y)).trans ((NSActOnOne.up ι).symm.map_inf _ _)
theorem eqEq_eq_eqEq6 (X Y : (eq58 T).Sub ι) : eqEq15 (X ⊔ Y) = eqEq15 X ⊔ eqEq15 Y :=
  (congrArg (NSActOnOne.up ι).symm (LatticeSystemStrictFintypeSubRel.lift_eq_lift2 X Y)).trans ((NSActOnOne.up ι).symm.map_sup _ _)
theorem eqEq_bot_sub_eq_low : eqEq15 (⊥ : (eq58 T).Sub ι) = low T ι :=
  (NSActOnOne.up ι).symm_apply_eq.2 <| LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot.trans <| by rw [low_eq_powerOf_one, NSActOnOne.pow_eq_eqGt]
theorem eqEq_top_sub_eq : eqEq15 (⊤ : (eq58 T).Sub ι) = T.o.pow ι :=
  (NSActOnOne.up ι).symm_apply_eq.2 <| LatticeSystemStrictFintypeSubRel.lift_top_eq_top.trans <| by rw [NSActOnOne.pow_eq_eqGt]
theorem eqEq_map_sub_eq (t : Matrix κ ι ℤ) (X : (eq58 T).Sub ι) :
    eqEq15 (X.map t : (eq58 T).Sub κ) = (eqEq15 X).map t ⊔ low T κ :=
  (NSActOnOne.up κ).symm_apply_eq.2 <| (LatticeSystemStrictFintypeSubRel.lift_map_sub_eq_lift_map t X).trans <| by
    rw [OrderIso.map_sup, NSActOnOne.map_eq_map_oneMul, low_eq_powerOf_one, NSActOnOne.pow_eq_eqGt, eqEq_eq_lift]
theorem eqEq_pullback_sub_eq (t : Matrix κ ι ℤ) (X : (eq58 T).Sub κ) :
    eqEq15 (X.pullback t : (eq58 T).Sub ι) = (eqEq15 X).pullback t ⊓ T.o.pow ι :=
  (NSActOnOne.up ι).symm_apply_eq.2 <| (LatticeSystemStrictFintypeSubRel.lift_pullback_sub_eq_lift_pullback t X).trans <| by
    rw [OrderIso.map_inf, NSActOnOne.pullback_eq_pullback_oneMul, NSActOnOne.pow_eq_eqGt, eqEq_eq_lift]
theorem rel_eqEq_eq_rel2 (X Y : (eq58 T).Sub ι) : T.rel (eqEq15 X) (eqEq15 Y) = (eq58 T).rel X Y := by
  rw [← NSActOnOne.rel_eq_rel7 T.toLatticeSystemRelFintypeSubImp, eqEq_eq_lift, eqEq_eq_lift]
  rfl
theorem aux125 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (eq58 T).Sub ι, eqEq15 X = S :=
  ⟨LatticeSystemStrictFintypeSubRel.eq52 powerOf_one_le rel_ne9 (NSActOnOne.up ι S), (NSActOnOne.up ι).symm_apply_eq.2 <| (NSActOnOne.carrierEq_theoremSub_eq_pow powerOf_one_le S).trans <|
    by rw [inf_eq_left.2 ho, ← low_eq_powerOf_one, sup_eq_left.2 h]⟩

private theorem mem58 {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem botFintype_eq_tov747052_eq : BotFintypeBot (M := (eq58 T).toLatticeSystem) fun ι _ => {X | eqEq15 X ∈ T.C ι} where
  bot _ _ := mem58 eqEq_bot_sub_eq_low low_mem
  inf {ι} _ X Y hX hY := mem58 (eqEq_eq_eqEq8 X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := mem58 (eqEq_eq_eqEq6 X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := mem58 (eqEq_map_sub_eq t X) ((T.C κ).sup_mem (T.fintypeMatrixMemMapMem t _ hX) low_mem)
  comap t X hX :=
    mem58 ((eqEq_pullback_sub_eq t X).trans (inf_comm _ _)) (T.field52 t _ Closed2.mem54 _ hX)

theorem absExists_eq_sub_abs (ι : Type) [Fintype ι] :
    ModularVal.absExistsZero (L := (eq58 T).Sub ι) {X | eqEq15 X ∈ T.C ι} ⊆ {X | eqEq15 X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.fintypeLe ι (T.closed (fun n => eqEq15 (Y n)) _ (fun n => ?_) ?_)
  · have h := T.fintypeMemPowerOfPowMem 1 _ (hY n)
    rwa [sup_eq_left.2 (eqEq_bot_sub_eq_low.ge.trans (eqEq15.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => ModularVal.zero_le_spread2 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [rel_eqEq_eq_rel2, rel_eqEq_eq_rel2, FinSystem.rel_eq_ofReal_rel, FinSystem.rel_eq_ofReal_rel, ModularVal.spread_eq_spread2, ModularVal.spread_eq_rel_add,
      ENNReal.ofReal_add (ModularVal.zero_le_rel ..) (ModularVal.zero_le_rel ..)]

theorem aux345 (T : Closed2) : Nonempty (Lift T ℤ) := by
  refine ⟨FinSystem.ofData _ (FinSystem.strictFintype_ofData_eqGt_eq botFintype_eq_tov747052_eq absExists_eq_sub_abs), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => eqEq15 (botFintype_eq_tov747052_eq.fn120.app ι X)) fun _ _ => eqEq15.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => eqEq_map_sub_eq t (botFintype_eq_tov747052_eq.fn120.app _ X), fun t X => eqEq_pullback_sub_eq t (botFintype_eq_tov747052_eq.fn120.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨botFintype_eq_tov747052_eq.range_app_eq.le ⟨X, rfl⟩, eqEq_bot_sub_eq_low.ge.trans (eqEq15.monotone bot_le),
      (eqEq15.monotone le_top).trans eqEq_top_sub_eq.le⟩
  · obtain ⟨X, rfl⟩ := aux125 h ho
    obtain ⟨Y, rfl⟩ := botFintype_eq_tov747052_eq.range_app_eq.ge (show X ∈ {X | eqEq15 X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [Closed2.fn262, ← low, ← eqEq_bot_sub_eq_low]
    exact congrArg ENNReal.toReal (rel_eqEq_eq_rel2 _ _).symm

theorem Lift.above_map_unit_eq (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.top_sub_eq_pow]
  exact l.map _ ⊤

theorem nonempty_lift (h : T.FintypeDecidableEqMemNeZero) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := aux345 T
  obtain ⟨N, ⟨B⟩⟩ := FinSystem.nonempty_appFintype4 l.M fun q hq => by
    have field49 : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.above_map_unit_eq, h _ Closed2.mem54 q hq, l.top_sub_eq_pow, sup_eq_left.2 low_le_low_le]
    have e := FinSystem.dimOf_eq_dimOf_map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [field49, top_inf_eq, left_eq_add] at e
    exact (FinSystem.eq282 bot_le (e.trans FinSystem.dimOf_bot_sub_eq.symm).le).symm
  exact ⟨l.aux4 B⟩

theorem nonempty_lift_zMod (P : ℕ) [hP : Fact P.Prime] (h : T.FintypeDecidableEqMem P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := aux345 T
  obtain ⟨N, ⟨B⟩⟩ := FinSystem.nonempty_appFintype l.M P <| l.above.injective <| by
    rw [l.above_map_unit_eq, h _ Closed2.mem54 P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.bot_sub_eq_pow, sup_idem]
  exact ⟨l.aux4 B⟩
end NSAboveMapUnit

end CoreLib
