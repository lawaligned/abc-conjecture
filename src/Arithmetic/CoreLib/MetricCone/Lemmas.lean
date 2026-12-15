module

public import Arithmetic.CoreLib.MetricCone.NrmEqNrmAnd

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {n n' m m' x y : X}

theorem Struct39.eq368 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (s3 : Struct39 n n' x) (ny : Struct39 n n' y)
    (h6 : Struct39 m m' x) (my : Struct39 m m' y) (eqElimEqGtEq : Struct39 m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← Struct39.eq520 hm (Struct39.box hm h6 eqElimEqGtEq) my, eq70 (x ⊞₂ n), ← Struct39.eq520 hn ny s3, eq70 y,
    Struct39.eq520 hm (Struct39.box hm h6 my) eqElimEqGtEq]

theorem Struct39.eq442 (hn : n ⊞₂ n' = 0) (s3 : Struct39 n n' x) (ny : Struct39 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (eq70 _ _).trans hn
  rw [Struct39.eq368 hn hn' s3 ny s3.symm ny.symm (struct50 hn).symm, hn, zero_eq]

theorem Struct39.inner__add_inner__add_inner__add_inner_ (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (s3 : Struct39 n n' x) (ny : Struct39 n n' y)
    (nm : Struct39 n n' m) (h6 : Struct39 m m' x) (my : Struct39 m m' y) (eqElimEqGtEq : Struct39 m m' n) :
    inner_ (x ⊞₂ n) (y ⊞₂ m) = inner_ x y + inner_ n y + (inner_ x m + inner_ n m) := by
  rw [Struct39.inner__add_inner__inner_ hm my (Struct39.box hm h6 eqElimEqGtEq), inner__eq_inner_ _ y, inner__eq_inner_ _ m, Struct39.inner__add_inner__inner_ hn s3 ny, Struct39.inner__add_inner__inner_ hn s3 nm,
    inner__eq_inner_ y, inner__eq_inner_ y, inner__eq_inner_ m, inner__eq_inner_ m]

end CoreLib.MetricCone
