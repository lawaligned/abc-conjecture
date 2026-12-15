module

public import Arithmetic.CoreLib.Closed.AppOneTheoremOne
import Arithmetic.CoreLib.NSAboveMapUnit.WindowOneEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity NSAboveMapUnit
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure Struct54 (T : Closed2) (K : Type) [Field K] where
  M : FinSystem.{0} K
  mass : M.totalOf = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  fintypeMemLe3 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FinSystem.dimOf (M := M) (ρ S) = T.fn262 S
  fintypeMemLe2 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.window 1 S) = ρ S
  fintypeMemLe : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  fintypeMatrixMemLePow : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (castMat K t)
  fintypeMatrixMem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.window 1 S ⊓ (T.window 1 B).pullback t) = ρ S ⊓ (ρ B).pullback (castMat K t)
  fintypeMemLePowImp : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.oplus B) = ((ρ S).oplus (ρ B) : M.Sub (ι ⊕ κ))

section Sec88
variable {T : Closed2} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def eqEq6 (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.window 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_eqEq_eq_window (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (eqEq6 l S) = T.window 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.window 1 S)).2 ⟨window_mem hS, le_sup_right, window2 ho⟩
  have e : eqEq6 l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def eqMassEqTotalOfEq (l : Lift T K) : T.Struct54 K where
  M := l.M
  mass := l.totalOf
  ρ := eqEq6 l
  surj B := ⟨l.above B, l.mem61 B, l.le_pow23 B,
    l.above.injective ((above_eqEq_eq_window l (l.mem61 B) (l.le_pow23 B)).trans (window_one_eq (l.low_le_low_le B)))⟩
  fintypeMemLe3 S hS ho := by rw [l.dimOf, above_eqEq_eq_window l hS ho, fn262, window, T.rel_eq_rel8, fn262]
  fintypeMemLe2 S hS ho := l.above.injective <| by
    rw [above_eqEq_eq_window l (window_mem hS) (window2 ho), above_eqEq_eq_window l hS ho]
    exact window_one_eq le_sup_right
  fintypeMemLe {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_eqEq_eq_window l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.eq435, above_eqEq_eq_window l hS ho, above_eqEq_eq_window l hS' ho']
    exact sup_sup_distrib_right _ _ _
  fintypeMatrixMemLePow t S hS ho := l.above.injective <| by
    rw [above_eqEq_eq_window l (T.fintypeMatrixMemMapMem t S hS) (map_le_pow t ho), l.map, above_eqEq_eq_window l hS ho, window, window, LatticeSystem.Sub.map3,
      sup_assoc, sup_eq_right.2 (low_map_le_low t)]
  fintypeMatrixMem t S hS ho B hB ho' := l.above.injective <| by
    rw [above_eqEq_eq_window l (T.field52 t _ (window_mem hS) _ (window_mem hB)) (inf_le_of_left_le (window2 ho)), l.eq476,
      l.comap, above_eqEq_eq_window l hS ho, above_eqEq_eq_window l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (window2 ho))]
    exact window_one_eq (le_inf le_sup_right (LatticeSystem.Sub.map_le_iff_le_pullback.1 ((low_map_le_low t).trans le_sup_right)))
  fintypeMemLePowImp S hS ho B hB ho' := l.above.injective <| by
    rw [above_eqEq_eq_window l (T.fintypeMemOplus S hS B hB) (oplus_le_pow ho ho'), l.above_oplus_sub_eq, above_eqEq_eq_window l hS ho,
      above_eqEq_eq_window l hB ho', window, window, window, LatticeSystem.Sub.oplus_eq_oplus, ← low_eq_low_oplus]
end Sec88

theorem nonempty_struct3 (T : Closed2) (h : T.FintypeDecidableEqMemNeZero) : Nonempty (T.Struct54 ℚ) :=
  (nonempty_lift h).map eqMassEqTotalOfEq
theorem nonempty_struct_zMod (T : Closed2) (P : ℕ) [Fact P.Prime] (h : T.FintypeDecidableEqMem P) :
    Nonempty (T.Struct54 (ZMod P)) := (nonempty_lift_zMod P h).map eqMassEqTotalOfEq

namespace Struct54
variable {T : Closed2} {K : Type} [Field K] (r : T.Struct54 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem pow_eq_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem rel_eq_rel_window {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.window 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.window 1 S') + T.rel S' (low T ι) := by
    rw [← T.rel_eq_rel8, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.rel_eq_rel8, T.rel_eq_rel8, window]
  have fin : T.rel S (T.window 1 S') ≠ ∞ := ne_top_of_le_ne_top (rel_low_ne ho) (T.rel_le_rel3 S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (FinSystem.rel_ne6 _ _) fin, ← r.M.rel_eq_rel8,
    FinSystem.rel_toReal_eq_dimOf le_sup_right, ← r.fintypeMemLe S hS ho S' hS' ho', r.fintypeMemLe3 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.fintypeMemLe3 _ hS' ho', fn262, fn262, add, ENNReal.toReal_add fin (rel_low_ne ho'), add_sub_cancel_right]
private theorem bot_sub_eq_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.fintypeMatrixMemLePow (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem eq_castMat_eq_gt (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (LatticeSystem.Sub.fn46 v V) = LatticeSystem.Sub.fn46 (castMat K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => LatticeSystem.Sub.along (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => LatticeSystem.Sub.along (fun j => castMat K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.bot_sub_eq_bot⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.fintypeMatrixMemMapMem (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := map_le_pow (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.fintypeMemLe _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.fintypeMatrixMemLePow _ _ (h i).1 (h i).2))⟩

private theorem le_iff_le_window {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.window 1 S' :=
  ⟨fun h => T.strict ((r.rel_eq_rel_window hS ho hS' ho').symm.trans (r.M.rel2 h)),
    fun h => (r.ρ.monotone h).trans (r.fintypeMemLe2 S' hS' ho').le⟩

section SysAction
variable {Γ : Type} [Group Γ] (a : T.SysAction Γ) (g : Γ) {S S' : T.Sub ι}

private theorem app_le_pow (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.le_iff_le3 g hS mem54).2 ho).trans (a.o g ι).le
private theorem app_low_eq_low : a.app g (low T ι) = low T ι := by rw [a.powerOf g 1 _ mem54, a.o]
private theorem app_window_one_eq (hS : S ∈ T.C ι) : a.app g (T.window 1 S) = T.window 1 (a.app g S) := by
  rw [window, a.sup g S hS _ low_mem, app_low_eq_low, window]
private theorem app_eq6 (hS : S ∈ T.C ι) : T.fn262 (a.app g S) = T.fn262 S := by
  rw [fn262, fn262, ← a.rel g S hS _ low_mem, app_low_eq_low]

private theorem app_le_app (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.le_iff_le_window (a.mem g S hS) (app_le_pow a g hS ho) (a.mem g S' hS') (app_le_pow a g hS' ho'), ← app_window_one_eq a g hS',
    a.le_iff_le3 g hS (window_mem hS')]
  exact (r.le_iff_le_window hS ho hS' ho').1 h

private def fn19 (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem eq_app2 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.fn19 a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.app_le_app a g hS' ho' hS ho e.le) (r.app_le_app a g hS ho hS' ho' e.ge)

private theorem top_sub_eq_top3 : r.fn19 a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.pow_eq_top, r.eq_app2 a g mem54 le_rfl, a.o]
private theorem bot_sub_eq_bot4 : r.fn19 a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.bot_sub_eq_bot, r.eq_app2 a g (T.bot_mem' ι) bot_le, a.bot_bot]
private theorem eq304 (X Y : r.M.Sub ι) : r.fn19 a g (X ⊔ Y) = r.fn19 a g X ⊔ r.fn19 a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.fintypeMemLe S hS ho S' hS' ho', r.eq_app2 a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.eq_app2 a g hS ho,
    r.eq_app2 a g hS' ho', a.sup g S hS S' hS',
    r.fintypeMemLe _ (a.mem g S hS) (app_le_pow a g hS ho) _ (a.mem g S' hS') (app_le_pow a g hS' ho')]
private theorem map_eq_map10 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.fn19 a g (X.map (castMat K t)) = (r.fn19 a g X).map (castMat K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.fintypeMatrixMemLePow t S hS ho, r.eq_app2 a g (T.fintypeMatrixMemMapMem t S hS) (map_le_pow t ho), r.eq_app2 a g hS ho, a.map g t S hS,
    r.fintypeMatrixMemLePow t _ (a.mem g S hS) (app_le_pow a g hS ho)]
private theorem pullback_castMat_eq_pullback (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.fn19 a g (X ⊓ Y.pullback (castMat K t)) = r.fn19 a g X ⊓ (r.fn19 a g Y).pullback (castMat K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.fintypeMatrixMem t S hS ho B hB ho',
    r.eq_app2 a g (T.field52 t _ (window_mem hS) _ (window_mem hB)) (inf_le_of_left_le (window2 ho)), r.eq_app2 a g hS ho,
    r.eq_app2 a g hB ho', a.field52 g t _ (window_mem hS) _ (window_mem hB), app_window_one_eq a g hS, app_window_one_eq a g hB,
    r.fintypeMatrixMem t _ (a.mem g S hS) (app_le_pow a g hS ho) _ (a.mem g B hB) (app_le_pow a g hB ho')]
private theorem eq450 (X Y : r.M.Sub ι) : r.fn19 a g (X ⊓ Y) = r.fn19 a g X ⊓ r.fn19 a g Y := by
  classical
  simpa using r.pullback_castMat_eq_pullback a g (1 : Matrix ι ι ℤ) X Y
private theorem pullback_eq_pullback2 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.fn19 a g (Y.pullback (castMat K t)) = (r.fn19 a g Y).pullback (castMat K t) := by
  simpa only [top_inf_eq, top_sub_eq_top3] using r.pullback_castMat_eq_pullback a g t ⊤ Y
end SysAction

theorem app_eq7 (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.SysAction Γ) :
    ∃ b : LatticeSystem.SysAction Γ r.M.toLatticeSystem,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FinSystem.dimOf (M := r.M) ((b.hom g).app ι B) = FinSystem.dimOf B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', castMat K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.fn19 a g, r.eq304 a g⟩, r.eq450 a g⟩, r.top_sub_eq_top3 a g, r.bot_sub_eq_bot4 a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.eq_app2 a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.map_eq_map10 a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.pullback_eq_pullback2 a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.eq_app2 a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.fn19 a (g * h) _ = r.fn19 a g (r.fn19 a h _)
    rw [r.eq_app2 a _ hS ho, r.eq_app2 a h hS ho, r.eq_app2 a g (a.mem h S hS) (app_le_pow a h hS ho), a.mul g h S hS]
  · change FinSystem.dimOf (r.fn19 a g _) = _
    rw [r.eq_app2 a g hS ho, r.fintypeMemLe3 _ (a.mem g S hS) (app_le_pow a g hS ho), r.fintypeMemLe3 S hS ho, app_eq6 a g hS]
end Struct54
end Closed2

end CoreLib
