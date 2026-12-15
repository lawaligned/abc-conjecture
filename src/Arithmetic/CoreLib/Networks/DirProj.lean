module

public import Arithmetic.CoreLib.Plane

@[expose] public section

noncomputable section
namespace CoreLib.Networks
variable {V : Type} [Fintype V]

def dirProj (θ : ℝ) (p : Plane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def fn191 (K : Set Plane) (θ : ℝ) : ℝ := sSup (dirProj θ '' K)

def mul6 (K : Set Plane) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, fn191 K θ) / 2

def integralZeroRange (y : V → Plane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, fn191 (Set.range y) θ) / 2

def integralMulRange (y : V → Plane) : ℝ := (∫ θ in Real.pi..2 * Real.pi, fn191 (Set.range y) θ) / 2

end CoreLib.Networks
