module

public import Arithmetic.CoreLib.ModP.ISupGeDef
public import Arithmetic.CoreLib.FinSystem.IsComplStepSub
public import Arithmetic.CoreLib.RFiltration.InnerEqSubInner

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP

section Lattice
variable {L : Type*} [ValLattice L]

def Eq7 (x y : RFiltration L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def carrierEqAbs (L : Type*) [ValLattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (carrierEqAbs L) (RFiltration L) where
  smul e x := RFiltration.pushforward ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem carrierEqAbs.smul_step_step (e : carrierEqAbs L) (x : RFiltration L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem carrierEqAbs.smul_eq_smul (e : carrierEqAbs L) (x y : RFiltration L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  RFiltration.pushforward_eq_pushforward2 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem carrierEqAbs.inner__smul_eq_inner_ (e : carrierEqAbs L) (x y : RFiltration L) : inner_ (e • x) (e • y) = inner_ x y :=
  RFiltration.inner__pushforward_eq_inner_2 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem carrierEqAbs.smul_indic_eq_indic (e : carrierEqAbs L) (S : L) : e • RFiltration.indic S = RFiltration.indic (e.1 S) :=
  RFiltration.pushforward_indic_eq_indic ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem carrierEqAbs.pred5 (e : carrierEqAbs L) {x x' y : RFiltration L} (h : RFiltration.Pred64 x x' y) :
    RFiltration.Pred64 (e • x) (e • x') (e • y) := fun a => by
  have aux25 := h a
  rwa [RFiltration.Pred37, ← inner__smul_eq_inner_ e, ← inner__smul_eq_inner_ e (RFiltration.indic _) x', smul_indic_eq_indic] at aux25

theorem step_le_step_sub_add {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : RFiltration L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [RFiltration.step_eq_step7, RFiltration.step_eq_step7]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 hb
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace Eq7
variable {x y z x' y' : RFiltration L} {c c' : ℝ}
theorem aux37 (x : RFiltration L) (hc : 0 ≤ c) : Eq7 x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : Eq7 x y c) : Eq7 y x c := ⟨h.2, h.1⟩
theorem trans (h : Eq7 x y c) (h' : Eq7 y z c') : Eq7 x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : Eq7 x y c) (hc : c ≤ c') : Eq7 x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : carrierEqAbs L) (h : Eq7 x y c) : Eq7 (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : Eq7 x y c) (h' : Eq7 x' y' c') : Eq7 (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨step_le_step_sub_add monotone_id (fun _ => rfl) h.1 h'.1, step_le_step_sub_add monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem aux340 {z' : RFiltration L} (hz : RFiltration.Opposite z z') (hx : RFiltration.Pred64 z z' x) (hy : RFiltration.Pred64 z z' y)
    (h : Eq7 (x ⊞₂ z) (y ⊞₂ z) c) : Eq7 x y c := by
  have sum := h.box (aux37 z' le_rfl)
  rwa [hz.eq528 hx, hz.eq528 hy, add_zero] at sum
end Eq7

def ExistsAtTopDiv (p : ℕ) {ι : Type} (x y : ℕ → ι → RFiltration L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, Eq7 (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace ExistsAtTopDiv
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → RFiltration L}
theorem aux37 (x : ℕ → ι → RFiltration L) : ExistsAtTopDiv p x x :=
  ⟨0, .of_forall fun D i => Eq7.aux37 (x D i) (zero_div _).ge⟩
theorem aux409 (h : ∀ D i, x D i = y D i) : ExistsAtTopDiv p x y := by
  obtain rfl : x = y := funext₂ h
  exact aux37 x
theorem symm (h : ExistsAtTopDiv p x y) : ExistsAtTopDiv p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : ExistsAtTopDiv p x y) (h' : ExistsAtTopDiv p y z) : ExistsAtTopDiv p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → carrierEqAbs L) (h : ExistsAtTopDiv p x y) : ExistsAtTopDiv p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : ExistsAtTopDiv p x y) (h' : ExistsAtTopDiv p x' y') :
    ExistsAtTopDiv p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : ExistsAtTopDiv p x y) (f : ℕ → ι' → ι) : ExistsAtTopDiv p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem aux207 {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, ExistsAtTopDiv p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : ExistsAtTopDiv p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem aux340 {z z' : RFiltration L} (hz : RFiltration.Opposite z z') (hx : ∀ D i, RFiltration.Pred64 z z' (x D i))
    (hy : ∀ D i, RFiltration.Pred64 z z' (y D i)) (h : ExistsAtTopDiv p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : ExistsAtTopDiv p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).aux340 hz (hx D i) (hy D i)
end ExistsAtTopDiv
end Lattice

variable {K : Type} [Field K] {M M' : FinSystem.{0} K}

abbrev LabelledNetwork (M : FinSystem.{0} K) := M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'

def Struct55 (φ : LabelledNetwork M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).mapEnd φ ≤ y.step (a - c)

def eqMapEndOne : (LabelledNetwork M)ˣ →* carrierEqAbs (M.Sub Unit) where
  toFun u := ⟨{ toFun := LatticeSystem.Sub.mapEnd u.1, invFun := LatticeSystem.Sub.mapEnd u⁻¹.1
                left_inv := LatticeSystem.Sub.mapEnd_one_mapEnd_inv u, right_inv := LatticeSystem.Sub.mapEnd_inv_one_mapEnd u
                map_rel_iff' := fun {a b} => ⟨fun h => (LatticeSystem.Sub.mapEnd_one_mapEnd_inv u a).ge.trans
                  ((LatticeSystem.Sub.mapEnd_le_mapEnd u⁻¹.1 h).trans (LatticeSystem.Sub.mapEnd_one_mapEnd_inv u b).le), LatticeSystem.Sub.mapEnd_le_mapEnd _⟩ },
    dimOf_eq_mapEnd_one u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext LatticeSystem.Sub.mapEnd_one_eq))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (LatticeSystem.Sub.mapEnd_mul_eq_mapEnd u.1 v.1)))
theorem eqMap_smul_step_eq (u : (LabelledNetwork M)ˣ) (x : M.F) (a : ℝ) : (eqMapEndOne u • x).step a = (x.step a).mapEnd u.1 := rfl

section SysAction
variable {G : Type} [Group G] (b : FinSystem.SysAction G M)
theorem inv_app_unit_app (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def eqAppUnit : G →* carrierEqAbs (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := inv_app_unit_app b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.fintypeSub4 g).le_iff_le3 }, b.dimOf g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end SysAction

def theoremHomTov747052 (Φ : M.toLatticeSystem.Hom M'.toLatticeSystem) : LabelledNetwork M →ₐ[K] LabelledNetwork M' := Φ.carrierEq_app_eq_and.choose
theorem app_unit_mapEnd_eq (Φ : M.toLatticeSystem.Hom M'.toLatticeSystem) (φ : LabelledNetwork M) (S : M.Sub Unit) :
    Φ.app Unit (S.mapEnd φ) = (Φ.app Unit S).mapEnd (theoremHomTov747052 Φ φ) := Φ.carrierEq_app_eq_and.choose_spec.2.1 φ Unit S
abbrev unitTheoremHom {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (x : M.F) : M'.F := FinSystem.fn101 Φ (h Unit) x
theorem unitTheorem_step_eq_app {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (x : M.F) (a : ℝ) :
    (unitTheoremHom h x).step a = Φ.app Unit (x.step a) := rfl
theorem unitTheorem_eqMap_smul_eq {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (u : (LabelledNetwork M)ˣ) (x : M.F) :
    unitTheoremHom h (eqMapEndOne u • x) = eqMapEndOne (Units.map (theoremHomTov747052 Φ).toMonoidHom u) • unitTheoremHom h x :=
  RFiltration.ext (funext fun a => app_unit_mapEnd_eq Φ u.1 (x.step a))
theorem unitTheorem_iff {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) {x y : M.F} {c : ℝ} :
    Eq7 (unitTheoremHom h x) (unitTheoremHom h y) c ↔ Eq7 x y c :=
  and_congr (forall_congr' fun _ => h.le_iff_le3) (forall_congr' fun _ => h.le_iff_le3)
theorem struct_theoremHom_unitTheorem_iff {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) {φ : LabelledNetwork M} {x y : M.F} {c : ℝ} :
    Struct55 (theoremHomTov747052 Φ φ) (unitTheoremHom h x) (unitTheoremHom h y) c ↔ Struct55 φ x y c :=
  forall_congr' fun a => by rw [unitTheorem_step_eq_app, unitTheorem_step_eq_app, ← app_unit_mapEnd_eq, h.le_iff_le3]
theorem eqApp_mul_eqMap_eq {G : Type} [Group G] (b : FinSystem.SysAction G M) (g : G) (u : (LabelledNetwork M)ˣ) :
    eqAppUnit b g * eqMapEndOne u = eqMapEndOne (Units.map (theoremHomTov747052 (b.hom g)).toMonoidHom u) * eqAppUnit b g :=
  Subtype.ext (OrderIso.ext (funext (app_unit_mapEnd_eq (b.hom g) u.1)))

namespace Struct55
variable {φ ψ : LabelledNetwork M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : Struct55 φ x y c) (hc : c ≤ c') : Struct55 φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem struct_zero (h : ∀ a, Stab φ (x.step a)) : Struct55 φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul (h : Struct55 φ y z c) (h' : Struct55 ψ x y c') : Struct55 (φ * ψ) x z (c + c') := fun a => by
  rw [LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, add_comm, ← sub_sub]
  exact (LatticeSystem.Sub.mapEnd_le_mapEnd φ (h' a)).trans (h _)
theorem trivObj : Struct55 0 x y c := fun _ => (LatticeSystem.Sub.mapEnd_zero_eq_bot _).trans_le bot_le
theorem add (h : Struct55 φ x y c) (h' : Struct55 ψ x y c) : Struct55 (φ + ψ) x y c :=
  fun a => (LatticeSystem.Sub.mapEnd_add_le_mapEnd φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : Struct55 φ x y c) : Struct55 (a • φ) x y c :=
  fun t => (LatticeSystem.Sub.mapEnd_smul_le_mapEnd a φ _).trans (h t)
theorem box (h : Struct55 φ x y c) (h' : Struct55 φ x' y' c') : Struct55 φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  step_le_step_sub_add (L := M.Sub Unit) (fun _ _ => LatticeSystem.Sub.mapEnd_le_mapEnd φ) (FinSystem.iSup_sub_mapEnd_eq φ) h h'
theorem struct_add2 (h : Struct55 φ y z c) (h' : Eq7 x y c') : Struct55 φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (LatticeSystem.Sub.mapEnd_le_mapEnd φ (h'.1 a)).trans (h _)
theorem struct_add (h : Struct55 φ x y c) (h' : Eq7 y z c') : Struct55 φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem struct_eqMap_smul_iff_struct_mul_one (u : (LabelledNetwork M)ˣ) : Struct55 φ (eqMapEndOne u • x) y c ↔ Struct55 (φ * u.1) x y c :=
  forall_congr' fun a => by rw [eqMap_smul_step_eq, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]
theorem struct_eqMap_smul_iff (u : (LabelledNetwork M)ˣ) : Struct55 φ x (eqMapEndOne u • y) c ↔ Struct55 (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]
    exact (eqMapEndOne u).1.symm_apply_le.symm
theorem conj (h : Struct55 φ x y c) {u : (LabelledNetwork M)ˣ} (hu : Commute φ u.1) :
    Struct55 φ (eqMapEndOne u • x) (eqMapEndOne u • y) c := by
  rwa [struct_eqMap_smul_iff_struct_mul_one, struct_eqMap_smul_iff, hu.eq, Units.inv_mul_cancel_left]
theorem aux340 {z' : M.F} (hz : RFiltration.Opposite z z') (hx : RFiltration.Pred64 z z' x) (hy : RFiltration.Pred64 z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : Struct55 φ (x ⊞₂ z) (y ⊞₂ z) c) : Struct55 φ x y c := by
  have sum := h.box (struct_zero hφ)
  rwa [hz.eq528 hx, hz.eq528 hy, add_zero] at sum
end Struct55
theorem eqMap_smul_iff_struct {u : (LabelledNetwork M)ˣ} {x y : M.F} {c : ℝ} :
    Eq7 (eqMapEndOne u • x) y c ↔ Struct55 u.1 x y c ∧ Struct55 u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (eqMapEndOne u).1.symm_apply_le.symm)

end CoreLib.JetTheory
