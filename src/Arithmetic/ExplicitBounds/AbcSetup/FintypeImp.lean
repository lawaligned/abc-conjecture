import Arithmetic.ExplicitBounds.ZeroLtAndMulOfExistsLam
import Arithmetic.ExplicitBounds.LogPlusEqLog
import Arithmetic.ExplicitBounds.LogPlusEvalLeAdd
import Arithmetic.ExplicitBounds.MaxNatAbsDen
import Arithmetic.ExplicitBounds.SumPrimesPadicValRatMul
import Arithmetic.ExplicitBounds.NSEq.AbsOneNone
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

section

namespace ExplicitBounds2.AbcSetup


theorem fintypeMv6 : NSEq.FintypeMvPolynomialImpTotalDegreeLe :=
    fun _ _ F z _ _ _ hF hA hB hc hz => logPlus_eval_le_add F z hF hA hB hc hz

theorem neZero11 : NSEq.NeZeroImpZeroLe := fun _ E _ hd hX => zero_lt_one_add_mul_pow_and E hd hX

theorem fintypeImp38 : NSEq.FintypeImpLogHeight₁ :=
    fun _ _ t _ hB hB₀ => not_dvd_of_exists_imp t hB hB₀

theorem aux374 : NSEq.FintypeClsPrimes :=
    fun _ _ cls _ _ _ hb f3 hd => zero_lt_and_mul_of_exists_lam cls hb f3 hd

theorem fintypeCls : NSEq.FintypeClsPrimesImpNe :=
    fun _ _ cls _ _ hx hy => sum_primes_padicValRat_mul cls hx hy

end ExplicitBounds2.AbcSetup
