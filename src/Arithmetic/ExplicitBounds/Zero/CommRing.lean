import Arithmetic.ExplicitBounds.Zero.VarTEqGt
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.PowWeightEqProd
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.MapEqGtEqEqGt

namespace ExplicitBounds2.NS393.Zero4

theorem mulPow3 (p : ℕ) [Fact p.Prime] : MulPowLe p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := FactPrimeFieldCharPZero.zero_lt_and_lt
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨h6, x2⟩ := FactPrimeFieldCharPZero.sumPow_eq_gt_true p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, h6, x2, fun i y =>
    ⟨FactPrimeFieldCharPZero.pow_div_mul_sumPow p s l hx i y,
      FactPrimeFieldCharPZero.pow_mul_sumPow_eq_pow_eq_gt p s l hl hx1 hx i y⟩⟩

theorem commRing12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CommRingAlgebraFinImpFin p K :=
  FactPrimeFieldCharPZero.pred_addOne_imp_pred p K

end ExplicitBounds2.NS393.Zero4
