module

public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {S : Set (X × X)} {n n' x x' y z : X}

theorem struct35 (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ inner_ z n) (h₂ : 0 ≤ inner_ z n') : Struct39 n n' z :=
  le_antisymm (inner__add_inner__le h z) (add_nonneg h₁ h₂)
theorem zero_le_inner_2 (h₁ : 0 ≤ inner_ z x) (h₂ : 0 ≤ inner_ z y) : 0 ≤ inner_ z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (inner__add_inner__inner_ z x y)

def Def4 (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, Struct39 q.1 q.2 z
def absExistsEqZeroAnd (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ Def4 S x ∧ Def4 S x' ∧ ∀ z, Def4 S z → Struct39 x x' z}
structure EqMem (S : Set (X × X)) : Prop where
  opposite2 : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  pred5 : ∀ q ∈ S, Def4 S q.1 ∧ Def4 S q.2

theorem absExistsEqZeroAnd.aux25 (hx : x ∈ absExistsEqZeroAnd S) : Def4 S x := hx.choose_spec.2.1
theorem absExistsEqZeroAnd.inner__add_inner__inner_ (hx : x ∈ absExistsEqZeroAnd S) (hy : Def4 S y) (hz : Def4 S z) : inner_ z (x ⊞₂ y) = inner_ z x + inner_ z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [eq70, Struct39.inner__add_inner__inner_ o (k y hy) (k z hz), add_comm]
theorem absExistsEqZeroAnd.eq520 (hx : x ∈ absExistsEqZeroAnd S) (hy : Def4 S y) (hz : Def4 S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [eq70 x (y ⊞₂ z), eq70 y z, Struct39.eq520 o (k z hz) (k y hy), eq70 z, eq70 x y]

namespace EqMem
variable (h : EqMem S)
include h
theorem mem61 (hn : (n, n') ∈ S) : n ∈ absExistsEqZeroAnd S :=
  ⟨n', h.opposite2 _ hn, (h.pred5 _ hn).1, (h.pred5 _ hn).2, fun _ hz => hz _ hn⟩
theorem def7 (hx : Def4 S x) (hy : Def4 S y) : Def4 S (x ⊞₂ y) :=
  fun q hq => Struct39.box (h.opposite2 q hq) (hx q hq) (hy q hq)
theorem zeroMem_absExists : ZeroMemSmulGeZero (absExistsEqZeroAnd S) where
  zero := ⟨0, zero_eq 0, fun q _ => struct_zero3 _ _, fun q _ => struct_zero3 _ _, fun z _ => by simp [Struct39]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', smul_zero2 o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).smul8 a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', x2, x3, ky', x4⟩ =>
    have sum := aux447 x2 o (x4 x k) (x4 x' k')
    ⟨x' ⊞₂ y', sum.1, h.def7 k x3, h.def7 k' ky', fun z hz => sum.2 z (x4 z hz) (c z hz)⟩
  add _ hx _ hy _ hz := absExistsEqZeroAnd.inner__add_inner__inner_ hx (absExistsEqZeroAnd.aux25 hy) (absExistsEqZeroAnd.aux25 hz)
theorem zeroZero_abs_mem_absExists (hz : Def4 S z) : ModP.ZeroZero {x | x ∈ absExistsEqZeroAnd S ∧ inner_ z x = 0} where
  zero := ⟨h.zeroMem_absExists.zero, inner__zero_eq_zero3 z⟩
  smul a x hx := ⟨h.zeroMem_absExists.smul a x hx.1, by rw [inner__smul_eq_mul_inner_2, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.zeroMem_absExists.box x hx.1 y hy.1, by
    rw [absExistsEqZeroAnd.inner__add_inner__inner_ hx.1 (absExistsEqZeroAnd.aux25 hy.1) hz, hx.2, hy.2, add_zero]⟩
end EqMem

end CoreLib.MetricCone
