import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

theorem factPrime112 : FactPrimeNeZero15 := by
  intro p _ _ W _ σ Γ _ _ Z x s i eqGt5 hx hi
  obtain ⟨𝒦, h6, hmem, -⟩ := zeroMem_and_mem_and_mem_inPolar eqGt5 hx
  rw [← bigSum_insert_eq_bigSum h6 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end Arithmetic2.E.NSIsUniformP
