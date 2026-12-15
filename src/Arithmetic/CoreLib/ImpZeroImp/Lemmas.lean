module

public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
public import Support.Struct.Lemmas

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace ImpZeroImp
variable {P : Type} (F : ImpZeroImp P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    fn3.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.zero_le8 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.eqZeroExp y (F.g y + 1), F.g y + 1, id,
    F.struct_eqZero y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.eqZero_eq_div y h0, mul_div_cancel₀ _ h0.ne']

theorem fn50 {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 :=
  NS248.Struct20.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3

theorem aux22 (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  have := fn3.pow_add_pow_le_pow_add_pow (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.eq137 b c, F.eq137 e a]
  exact this

end ImpZeroImp

end CoreLib
