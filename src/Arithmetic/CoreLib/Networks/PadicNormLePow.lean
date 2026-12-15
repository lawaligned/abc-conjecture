module

public import Arithmetic.CoreLib.Networks.EqGtGNonneg

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def PadicNormLePow (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop := ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def sInfAbsExists (F : ImpZeroImp P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, t j ≠ 0 ∧ PadicNormLePow ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (defSumLogStruct (t j) y) - m j) / G))}

def absExistsZero (F : ImpZeroImp P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = sInfAbsExists F ℓ G (powerOf n T) y / n}

structure FinImpFinsetFinImp (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def FinImpFinsetFinImp.fn161 (z : FinImpFinsetFinImp V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  aux3 (X := fun i _ => Fin (z.n i + 1)) fun i => allEq (z.S i)

def sInfAbsExistsFinImpEq (F : ImpZeroImp P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : FinImpFinsetFinImp V, r = absExistsZero F ℓ G (tensorProd T z.fn161) y - F.val (defSumLogStruct z.fn161 y)}

def Struct8 (F : ImpZeroImp P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop := ∀ z : FinImpFinsetFinImp V, F.val (defSumLogStruct z.fn161 y) ≤ absExistsZero F ℓ G z.fn161 y

theorem FinImpFinsetFinImp.ne_zero47 (z : FinImpFinsetFinImp V) : z.fn161 ≠ 0 := aux_ne_zero fun _ => allEq_eq_ne_zero _
theorem FinImpFinsetFinImp.integral3 (z : FinImpFinsetFinImp V) : Integral z.fn161 := Integral.aux3 fun _ => integral_allEq_eq _

end CoreLib.Networks
