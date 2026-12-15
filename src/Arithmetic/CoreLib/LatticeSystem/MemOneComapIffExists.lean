module

public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def oneComapEqGt (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem mem_one_iff_mem_oneComap {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.oneComapEqGt := Iff.rfl
theorem oneComap_le_oneComap (h : U ≤ V) : U.oneComapEqGt ≤ V.oneComapEqGt := fun _ hw => h hw
theorem le229 (h : ∀ w ∈ U.oneComapEqGt, w ∈ V.oneComapEqGt) : U ≤ V := fun x hx => h (x ()) hx
theorem mem_oneComap_iff_mem_oneComap_and_mem : w ∈ (U ⊓ V).oneComapEqGt ↔ w ∈ U.oneComapEqGt ∧ w ∈ V.oneComapEqGt := Iff.rfl
theorem mem_oneComap_iff_exists_mem_oneComap_exists : w ∈ (U ⊔ V).oneComapEqGt ↔ ∃ a ∈ U.oneComapEqGt, ∃ b ∈ V.oneComapEqGt, a + b = w :=
  mem_one_iff_exists_mem_one_exists.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem mem_oneComap_iff_exists : w ∈ (U ⊔ V).oneComapEqGt ↔ ∃ a ∈ U.oneComapEqGt, w - a ∈ V.oneComapEqGt :=
  mem_oneComap_iff_exists_mem_oneComap_exists.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem mem_top_sub_unit_oneComap (w : M.W) : w ∈ (⊤ : M.Sub Unit).oneComapEqGt := trivial
theorem mem_bot_sub_unit_oneComap_iff_eq : w ∈ (⊥ : M.Sub Unit).oneComapEqGt ↔ w = 0 :=
  mem_bot_sub_one_iff_eq_zero.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem mem_map_oneComap_iff {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).oneComapEqGt ↔ ∃ x ∈ A.1, actOn M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem mem_mapEnd_oneComap_iff_exists_mem_oneComap {f : M.carrierEqAbsExistsMemMul_mem'} : w ∈ (U.mapEnd f).oneComapEqGt ↔ ∃ v ∈ U.oneComapEqGt, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, fn94, e⟩ => ⟨fun _ => v, fn94, funext fun _ => e⟩⟩
theorem mem_oneComap_iff_one {f : M.carrierEqAbsExistsMemMul_mem'} : w ∈ (U.oneComapCompLeft f).oneComapEqGt ↔ f.1 w ∈ U.oneComapEqGt := Iff.rfl
end Sub
end LatticeSystem

end CoreLib
