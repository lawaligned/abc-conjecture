module

public import Arithmetic.CoreLib.FinSystem.EqDimOf
public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] {M N P : FinSystem.{u} R}
open MetricCone
section Sec99
variable (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (h : ∀ A : M.Sub Unit, dimOf (M := N) (φ.app Unit A) = dimOf A)
@[simp] theorem step_eq_app_unit (x : M.F) (a : ℝ) : (fn101 φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry4 : Isometry (fn101 φ h) := .of_dist_eq (RFiltration.dist_pushforward_eq_dist2 _ _ _ φ.app_eq_app)
theorem eq551 (x y : M.F) : fn101 φ h (x ⊞₂ y) = fn101 φ h x ⊞₂ fn101 φ h y :=
  RFiltration.pushforward_eq_pushforward2 _ _ _ φ.app_eq_app x y
theorem smul_eq_smul42 (t : ℝ≥0) (x : M.F) : fn101 φ h (t • x) = t • fn101 φ h x := RFiltration.pushforward_smul_eq_smul _ _ _ t x
theorem zero_eq_zero29 : fn101 φ h 0 = 0 := RFiltration.pushforward_zero_eq_zero _ _ _
theorem inner__eq_inner_14 (x y : M.F) : inner_ (fn101 φ h x) (fn101 φ h y) = inner_ x y := RFiltration.inner__pushforward_eq_inner_2 _ _ _ φ.app_eq_app x y
theorem lawOn_eq_lawOn7 (x : M.F) : (fn101 φ h x).lawOn = x.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ x
theorem aux_eq_aux13 (A : ℝ≥0) (x : M.F) : fn101 φ h (x.aux11 A) = (fn101 φ h x).aux11 A := RFiltration.pushforward_aux_eq_aux _ _ _ A x
theorem opposite10 {x x' : M.F} (e : RFiltration.Opposite x x') : RFiltration.Opposite (fn101 φ h x) (fn101 φ h x') :=
  e.pushforward _ _ _ ((isometry4 φ h).dist_eq x x')
end Sec99

structure SysAction (G : Type) [Group G] (M : FinSystem.{u} R) extends LatticeSystem.SysAction G M.toLatticeSystem where
  dimOf : ∀ g ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := M) ((hom g).app ι S) = FinSystem.dimOf S
namespace SysAction
variable {G : Type} [Group G] (a : SysAction G M)
theorem fintypeSub4 (g : G) : FintypeSubDimOf (a.hom g) := a.dimOf g
def unit2 (g : G) (x : M.F) : M.F := fn101 (a.hom g) (a.dimOf g Unit) x
@[simp] theorem step_eq_step13 (g : G) (x : M.F) (c : ℝ) : (a.unit2 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem unit_one_eq (x : M.F) : a.unit2 1 x = x := RFiltration.ext (funext fun _ => a.one Unit _)
theorem unit_mul_eq_unit (g h : G) (x : M.F) : a.unit2 (g * h) x = a.unit2 g (a.unit2 h x) :=
  RFiltration.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def smulEqOne_smulEqMul_smul : MulAction G M.F where
  smul := a.unit2
  one_smul := a.unit_one_eq
  mul_smul := a.unit_mul_eq_unit
theorem unit_eq_unit8 (g : G) (x y : M.F) : a.unit2 g (x ⊞₂ y) = a.unit2 g x ⊞₂ a.unit2 g y := eq551 _ _ x y
theorem unit_zero_eq_zero (g : G) : a.unit2 g 0 = 0 := zero_eq_zero29 _ _
def pullback {H : Type} [Group H] (f : H →* G) : SysAction H M := ⟨a.toSysAction.pullback f, fun h => a.dimOf (f h)⟩
@[simp] theorem pullback_unit_eq_unit {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.pullback f).unit2 h x = a.unit2 (f h) x := rfl
end SysAction
end FinSystem

end CoreLib
