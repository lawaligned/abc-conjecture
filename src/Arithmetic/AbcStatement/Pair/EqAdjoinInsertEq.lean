import Arithmetic.AbcStatement.Pair.SumHeightOneSpectrumExists

section

namespace AbcStatement2.Pair

open MvPolynomial

variable (P : Pair)

def adjoinInsertAeval (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem mem_adjoinInsert (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.adjoinInsertAeval g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem aeval_inv_mem_adjoinInsert (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.adjoinInsertAeval g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem adjoinInsert (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.adjoinInsertAeval g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [adjoinInsertAeval]

def SubalgebraMemDef.eqAdjoinInsertEq {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.adjoinInsertAeval g) : P.SubalgebraMemDef f where
  A := P.adjoinInsertAeval g
  fg := P.adjoinInsert g
  mem4 := P.mem_adjoinInsert g
  mem2 := hf

end AbcStatement2.Pair
