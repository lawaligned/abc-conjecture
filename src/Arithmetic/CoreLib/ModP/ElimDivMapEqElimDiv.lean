module

public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAux22

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem maxNat_map_eq_maxNat (f g : k[X]) : maxNatDegreeDef (f.map φ) (g.map φ) = maxNatDegreeDef f g := by
  simp [maxNatDegreeDef]

theorem elimEq_map_eq_elimEq_map (l : OnePoint k) (f g : k[X]) : elimEqGtSubMul (l.map φ) (f.map φ) (g.map φ) = (elimEqGtSubMul l f g).map φ := by
  cases l <;> simp [elimEqGtSubMul]

theorem elimSub_map_eq_elimSub (b : OnePoint k) (D : ℕ) (q : k[X]) : elimSubNatDegree (b.map φ) D (q.map φ) = elimSubNatDegree b D q := by
  cases b
  · simp [elimSubNatDegree]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem mulAdd_map_eq_mulAdd (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    mulAdd_sub_one a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = mulAdd_sub_one a b l f g := by
  by_cases h₀ : elimEqGtSubMul l f g = 0 <;> simp [mulAdd_sub_one, maxNat_map_eq_maxNat, elimEq_map_eq_elimEq_map, elimSub_map_eq_elimSub, h₀]

theorem div_eq_div_map (x y : k) : div2 (φ x) (φ y) = (div2 x y).map φ := by
  by_cases hx : x = 0 <;> simp [div2, hx]

theorem elimDiv_map_eq_elimDiv (f g : k[X]) (s : OnePoint k) :
    elimDivCoeff (f.map φ) (g.map φ) (s.map φ) = (elimDivCoeff f g s).map φ := by
  cases s <;> simp [elimDivCoeff, maxNat_map_eq_maxNat, div_eq_div_map]

end CoreLib.ModP.NSAux22
