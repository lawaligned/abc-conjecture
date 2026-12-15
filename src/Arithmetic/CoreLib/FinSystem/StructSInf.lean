module

public import Arithmetic.CoreLib.FinSystem.EqDimOf

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem struct_sSup {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, LatticeSystem.Struct70 𝒰 ι A) : LatticeSystem.Struct70 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem struct_sInf {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, LatticeSystem.Struct70 𝒰 ι A) : LatticeSystem.Struct70 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end FinSystem

end CoreLib
