import Arithmetic.ExplicitBounds.ZeroZero.ZModPowMulZMod
import Arithmetic.ExplicitBounds.ZeroZero.ZeroLeSumTotalAnd
import Arithmetic.ExplicitBounds.ZeroZero.MulExpLePow
import Arithmetic.ExplicitBounds.ZeroZero.AddOneAddLam
import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.NSDivMulPow.Lemmas
import Arithmetic.CoreLib.NSDivMulPow.NrmEqEqAverageEq
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.IntegralPowGaussianReal
import Arithmetic.CoreLib.HasSumPrimesEqGt
import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
import Arithmetic.CoreLib.NSFinMulTheorem.DistPushforwardEqOneNamespaceOne
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype
import Arithmetic.CoreLib.DegreeFn.DataFin
import Arithmetic.CoreLib.NSDef.DistPushforwardEqOneNamespaceOnePowLeMul
import Arithmetic.CoreLib.DegreeFn.DataFin2
import Arithmetic.CoreLib.NSAuxTruncLe.PadicValIntMulMassSub
import Arithmetic.CoreLib.NSAuxTruncLe.SumMemRangeMulEqAdd
import Arithmetic.CoreLib.DegreeFn.SumMemPadicValInt
import Arithmetic.CoreLib.DegreeFn.DataStruct
import Arithmetic.CoreLib.NSStruct.EqBoxProdPullbackCastMat
import Arithmetic.CoreLib.DegreeFn.StructBoxProd
import Arithmetic.CoreLib.NSAbsLe.EqElimCastSucc
import Arithmetic.CoreLib.NSAbsLeBinary.SumMemRangeMulProdOneBoxProdPowSub
import Arithmetic.CoreLib.NSAbsLeBinary.SumMemPadicValIntMul
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.IntegralPowMulGaussianReal
import Arithmetic.E.NSAbsSomeEq.ValLatticePredImp
import Arithmetic.G.Lemmas
import Arithmetic.CoreLib.ISupAlongEq
import Arithmetic.CoreLib.JetTheory.Lemmas6
import Arithmetic.CoreLib.InclOfFintypeSub.NonemptyGlobalSystem
import Arithmetic.CoreLib.NonemptyDegreeFn

noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib Arithmetic2 Arithmetic2.E

private theorem mul_pow_le3 {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (tendstoAtTop : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := tendstoAtTop

private theorem mul_pow_le_pow {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem mem_insertPow_pow_le {n b C Q : ℕ} {c₀ J t : ℝ} (h6 : LogLeAnd n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ insertPowRange J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (insertPowRange J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h8 : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have tendstoAtTop : 8 * t ^ 2 ≤ J := mul_pow_le3 (by linarith) h6.powMulAddLe
  have h9 : 0 ≤ J := by linarith [h6.le12]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h10 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h9 (by norm_num) h12
  have h11 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h9 (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [insertPowRange, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold divPowAdd
      constructor <;> nlinarith
  · have hc : (insertPowRange J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => divPowAdd J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((insertPowRange J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (insertPowRange J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := mul_pow_le_pow hQ' ht

theorem le_and_zero_lt {T : Arithmetic2.Problem} {s : JetTheory.ZeroZero2} {m : ℕ} (hyp :
    NSAbsSomeEq.LeLe T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have h6 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end ExplicitBounds2.ZeroZero2
