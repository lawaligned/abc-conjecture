module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K]
structure SysAction (G : Type) [Group G] (M : FinSystem.{0} K) extends LatticeSystem.SysAction G M.toLatticeSystem where
  dimOf : ∀ g ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := M) ((hom g).app ι S) = FinSystem.dimOf S
variable {G G' : Type} [Group G] [Group G'] {M N P : FinSystem.{0} K}
def SysAction.unit2 (a : SysAction G M) (g : G) (x : M.F) : M.F := FinSystem.fn101 (a.hom g) (a.dimOf g Unit) x
def SysAction.comp (a : SysAction G M) (ρ : G' →* G) : SysAction G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  dimOf g := a.dimOf (ρ g)
@[simp] theorem SysAction.comp_unit_eq_unit (a : SysAction G M) (ρ : G' →* G) (g x) : (a.comp ρ).unit2 g x = a.unit2 (ρ g) x := rfl

structure FintypeSubApp (a : SysAction G M) (b : SysAction G N) extends FinSystem.FintypeSubImp M N where
  field157 : ∀ g ι [Fintype ι] (S : M.Sub ι), eq53 ι ((a.hom g).app ι S) = (b.hom g).app ι (eq53 ι S)
structure HomTov747052DimOf (a : SysAction G M) (b : SysAction G N) where
  hom : M.toLatticeSystem.Hom N.toLatticeSystem
  dimOf : ∀ ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := N) (hom.app ι S) = FinSystem.dimOf S
  field157 : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : SysAction G M} {b : SysAction G N} {c : SysAction G P}
def FintypeSubApp.unit2 (d : FintypeSubApp a b) (x : M.F) : N.F := d.toFintypeSubImp.unit2 x
def HomTov747052DimOf.unit2 (i : HomTov747052DimOf a b) (x : M.F) : N.F := FinSystem.fn101 i.hom (i.dimOf Unit) x
theorem app_oplus_eq_app (φ : M.toLatticeSystem.Hom N.toLatticeSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.oplus B) = (φ.app ι A).oplus (φ.app κ B) := φ.app_oplus_eq_app_oplus_app A B
def HomTov747052DimOf.eq54 (i : HomTov747052DimOf a b) : FintypeSubApp a b where
  eq53 ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  dimOfEqDimOf := i.dimOf
  top_eq ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.fintypeMatrix2 t A).ge
  le_comap t B := (i.hom.fintypeMatrix3 t B).le
  field86 A B := app_oplus_eq_app i.hom A B
  field157 := i.field157
@[simp] theorem HomTov747052DimOf.unit_eq_unit6 (i : HomTov747052DimOf a b) (x) : i.eq54.unit2 x = i.unit2 x := rfl
def FintypeSubApp.trans (d : FintypeSubApp a b) (d' : FintypeSubApp b c) : FintypeSubApp a c where
  eq53 ι _ := (d'.eq53 ι).comp (d.eq53 ι)
  dimOfEqDimOf ι _ A := (d'.dimOfEqDimOf ι _).trans (d.dimOfEqDimOf ι A)
  top_eq ι _ := by simp [d.top_eq, d'.top_eq]
  map_le t A := (d'.map_le t _).trans ((d'.eq53 _).mono (d.map_le t A))
  le_comap t B := ((d'.eq53 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  field86 A B := by simp [d.field86, d'.field86]
  field157 g ι _ S := by simp [d.field157, d'.field157]
@[simp] theorem FintypeSubApp.trans_unit_eq_unit (d : FintypeSubApp a b) (d' : FintypeSubApp b c) (x) :
    (d.trans d').unit2 x = d'.unit2 (d.unit2 x) := rfl
def HomTov747052DimOf.trans (i : HomTov747052DimOf a b) (i' : HomTov747052DimOf b c) : HomTov747052DimOf a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           fintypeMatrix2 t A := by simp [i.hom.fintypeMatrix2, i'.hom.fintypeMatrix2]
           fintypeMatrix3 t A := by simp [i.hom.fintypeMatrix3, i'.hom.fintypeMatrix3] }
  dimOf ι _ S := (i'.dimOf ι _).trans (i.dimOf ι S)
  field157 g ι _ S := by simp [i.field157, i'.field157]
@[simp] theorem HomTov747052DimOf.trans_unit_eq_unit (i : HomTov747052DimOf a b) (i' : HomTov747052DimOf b c) (x) : (i.trans i').unit2 x = i'.unit2 (i.unit2 x) := rfl
def HomTov747052DimOf.aux37 (a : SysAction G M) : HomTov747052DimOf a a where
  hom := { app ι _ := BoundedLatticeHom.id _, fintypeMatrix2 _ _ := rfl, fintypeMatrix3 _ _ := rfl }
  dimOf _ _ _ := rfl
  field157 _ _ _ _ := rfl
@[simp] theorem HomTov747052DimOf.aux_unit_eq (x) : (HomTov747052DimOf.aux37 a).unit2 x = x := rfl
def FintypeSubApp.eq52 (d : FintypeSubApp a b) (ρ : G' →* G) : FintypeSubApp (a.comp ρ) (b.comp ρ) :=
  { d.toFintypeSubImp with field157 := fun g => d.field157 (ρ g) }
def HomTov747052DimOf.eq52 (i : HomTov747052DimOf a b) (ρ : G' →* G) : HomTov747052DimOf (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, dimOf := i.dimOf, field157 := fun g => i.field157 (ρ g) }
@[simp] theorem FintypeSubApp.unit_eq_unit9 (d : FintypeSubApp a b) (ρ : G' →* G) (x) : (d.eq52 ρ).unit2 x = d.unit2 x := rfl
@[simp] theorem HomTov747052DimOf.unit_eq_unit9 (i : HomTov747052DimOf a b) (ρ : G' →* G) (x) : (i.eq52 ρ).unit2 x = i.unit2 x := rfl

theorem SysAction.unit_one_eq (x : M.F) : a.unit2 1 x = x := RFiltration.ext (funext fun _ => a.one Unit _)
theorem SysAction.unit_mul_eq_unit (g h) (x : M.F) : a.unit2 (g * h) x = a.unit2 g (a.unit2 h x) :=
  RFiltration.ext (funext fun _ => a.mul g h Unit _)
theorem FintypeSubApp.unit_eq_unit16 (d : FintypeSubApp a b) (g x) : d.unit2 (a.unit2 g x) = b.unit2 g (d.unit2 x) :=
  RFiltration.ext (funext fun _ => d.field157 g Unit _)
theorem HomTov747052DimOf.unit_eq_unit16 (i : HomTov747052DimOf a b) (g x) : i.unit2 (a.unit2 g x) = b.unit2 g (i.unit2 x) :=
  RFiltration.ext (funext fun _ => i.field157 g Unit _)
theorem totalOf_eq_totalOf2 (d : FinSystem.FintypeSubImp M N) : N.totalOf = M.totalOf := by
  rw [FinSystem.totalOf, FinSystem.totalOf, ← d.dimOfEqDimOf Unit ⊤, d.top_eq]
section Sec99
variable (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (h : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
theorem isometry5 : Isometry (FinSystem.fn101 φ h) := FinSystem.isometry4 φ h
theorem inner__eq_inner_15 (x y) : inner_ (FinSystem.fn101 φ h x) (FinSystem.fn101 φ h y) = inner_ x y := FinSystem.inner__eq_inner_15 φ h x y
theorem nrm_eq_nrm16 (x) : nrm (FinSystem.fn101 φ h x) = nrm x := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x x).2
theorem eq551 (x y) : FinSystem.fn101 φ h (x ⊞₂ y) = FinSystem.fn101 φ h x ⊞₂ FinSystem.fn101 φ h y := FinSystem.eq551 φ h x y
theorem smul_eq_smul42 (t : ℝ≥0) (x) : FinSystem.fn101 φ h (t • x) = t • FinSystem.fn101 φ h x := RFiltration.pushforward_smul_eq_smul _ _ _ t x
theorem zero_eq_zero29 : FinSystem.fn101 φ h 0 = 0 := FinSystem.zero_eq_zero29 φ h
theorem average_eq_average4 (x) : (FinSystem.fn101 φ h x).average = x.average := FinSystem.average_eq_average4 φ h x
theorem indic_eq_indic_app (S) : FinSystem.fn101 φ h (RFiltration.indic S) = RFiltration.indic (φ.app Unit S) := RFiltration.pushforward_indic_eq_indic _ _ _ S
theorem aux_eq_aux13 (A x) : FinSystem.fn101 φ h (RFiltration.aux11 A x) = RFiltration.aux11 A (FinSystem.fn101 φ h x) :=
  RFiltration.pushforward_aux_eq_aux _ _ _ A x
theorem opposite10 {x y} : RFiltration.Opposite (FinSystem.fn101 φ h x) (FinSystem.fn101 φ h y) ↔ RFiltration.Opposite x y := FinSystem.opposite_iff_opposite φ h
theorem pred82 {x y z} :
    RFiltration.Pred64 (FinSystem.fn101 φ h x) (FinSystem.fn101 φ h y) (FinSystem.fn101 φ h z) ↔ RFiltration.Pred64 x y z := by
  refine forall_congr' fun t => ?_
  rw [RFiltration.Pred37, RFiltration.Pred37, FinSystem.step_eq_app_unit, ← indic_eq_indic_app φ h, inner__eq_inner_15, inner__eq_inner_15]
end Sec99
section Sec72
variable (d : FinSystem.FintypeSubImp M N)
theorem inner__le_inner__unit3 (x y) : inner_ x y ≤ inner_ (d.unit2 x) (d.unit2 y) := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x y).1
theorem nrm_unit_eq_nrm3 (x) : nrm (d.unit2 x) = nrm x := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x x).2
theorem lipschitzWith_one_unit2 : LipschitzWith 1 d.unit2 := RFiltration.lipschitzWith_one_pushforward _ (d.dimOfEqDimOf Unit) (d.top_eq Unit)
theorem unit_smul_eq_smul3 (t : ℝ≥0) (x) : d.unit2 (t • x) = t • d.unit2 x := RFiltration.pushforward_smul_eq_smul _ _ _ t x
theorem unit_average_eq_average4 (x) : (d.unit2 x).average = x.average := RFiltration.pushforward_average_eq_average _ _ _ x
theorem unit_lawOn_eq_lawOn (x) : (d.unit2 x).lawOn = x.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ x
theorem unit_eq_unit14 {x y} (h : inner_ (d.unit2 x) (d.unit2 y) ≤ inner_ x y) : d.unit2 (x ⊞₂ y) = d.unit2 x ⊞₂ d.unit2 y :=
  RFiltration.pushforward_eq_pushforward _ _ _ x y (h.antisymm (inner__le_inner__unit3 d x y))
theorem opposite12 {x y} (h : RFiltration.Opposite (d.unit2 x) (d.unit2 y)) : RFiltration.Opposite x y := by
  obtain ⟨hn, hi, -⟩ := nrm_eq_nrm_and h
  rw [nrm_unit_eq_nrm3, nrm_unit_eq_nrm3] at hn
  rw [nrm_unit_eq_nrm3] at hi
  exact eq_zero49 hn (hi ▸ inner__le_inner__unit3 d x y)
theorem pred_unit_and_inner_ {x x' z} (h : RFiltration.Opposite (d.unit2 x) (d.unit2 x')) (hz : RFiltration.Pred64 x x' z) :
    RFiltration.Pred64 (d.unit2 x) (d.unit2 x') (d.unit2 z) ∧ inner_ (d.unit2 z) (d.unit2 x) = inner_ z x ∧
      inner_ (d.unit2 z) (d.unit2 x') = inner_ z x' := by
  have h₀ := ((opposite12 d h).eq_pred_iff z).1 hz
  have h₁ := h.inner__inner__le (d.unit2 z)
  have h₂ := inner__le_inner__unit3 d z x
  have h₃ := inner__le_inner__unit3 d z x'
  exact ⟨(h.eq_pred_iff _).2 (by linarith), by linarith, by linarith⟩
end Sec72
theorem pred_and_pred2 {L : Type*} [ValLattice L] {x x' n n' : RFiltration L} (hx : RFiltration.Opposite x x') (hn : RFiltration.Opposite n n')
    (h : RFiltration.Pred64 n n' x) (h' : RFiltration.Pred64 n n' x') : RFiltration.Pred64 x x' n ∧ RFiltration.Pred64 x x' n' := by
  have h₁ := (hn.eq_pred_iff x).1 h
  have h₂ := (hn.eq_pred_iff x').1 h'
  have h₃ := hx.inner__inner__le n
  have h₄ := hx.inner__inner__le n'
  rw [inner__eq_inner_ x, inner__eq_inner_ x] at h₁
  rw [inner__eq_inner_ x', inner__eq_inner_ x'] at h₂
  exact ⟨(hx.eq_pred_iff n).2 (by linarith), (hx.eq_pred_iff n').2 (by linarith)⟩

structure Struct25 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : FinSystem.{0} K
  a : SysAction G M
  one : M.totalOf = 1
@[reducible] def Struct25.eq52 (O : Struct25 K G) (ρ : G' →* G) : Struct25 K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure Struct62 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : Struct25 K G
  tgt : Struct25 K G
  d : FintypeSubApp src.a tgt.a
@[reducible] def Struct62.eq52 (S : Struct62 K G) (ρ : G' →* G) : Struct62 K G' := ⟨S.src.eq52 ρ, S.tgt.eq52 ρ, S.d.eq52 ρ⟩
@[reducible] def Struct25.eq9 (O : Struct25 K G) : Struct62 K G := ⟨O, O, (HomTov747052DimOf.aux37 O.a).eq54⟩
structure Ext (S T : Struct62 K G) where
  i : HomTov747052DimOf S.src.a T.src.a
  i' : HomTov747052DimOf S.tgt.a T.tgt.a
  comm : ∀ x, T.d.unit2 (i.unit2 x) = i'.unit2 (S.d.unit2 x)
def Ext.aux37 (S : Struct62 K G) : Ext S S := ⟨HomTov747052DimOf.aux37 _, HomTov747052DimOf.aux37 _, fun _ => rfl⟩
def Ext.trans {S T U : Struct62 K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.eq52 {S T : Struct62 K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.eq52 ρ) (T.eq52 ρ) :=
  ⟨E.i.eq52 ρ, E.i'.eq52 ρ, E.comm⟩
def Struct3 (a : SysAction G M) : Prop :=
  ∀ u : M.F, (∀ g, a.unit2 g u = u) → ∃ (N : FinSystem.{0} K) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := N) (φ.app ι A) = FinSystem.dimOf A) (u' : N.F),
    RFiltration.Opposite (FinSystem.fn101 φ (h Unit) u) u' ∧ ∀ x, RFiltration.Pred64 (FinSystem.fn101 φ (h Unit) u) u' (FinSystem.fn101 φ (h Unit) x)

end CoreLib.ModP
