import Arithmetic.Assembly.Reduction
import Arithmetic.Assembly.TransferHolds
import Arithmetic.E.Lifting.LiftsHold

namespace Arithmetic2.CurveHeights2
def mulPowDefEqAdd (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def addOneMul4 (c n E k : ℕ) : ℕ := (k + 1) * Assembly.transferBound c n E ^ 2
def addOneMulAddMulMulAdd (a s n k : ℕ) : ℕ :=
  addOneMul4 ((2 * s + 3) * a) n (Assembly.mulAddPow2 s k) (AbcSetup.innerBound a s n k)
def mulPowAddOne (a s n k : ℕ) : ℕ := (mulPowDefEqAdd (addOneMulAddMulMulAdd a s n k) + 1) * AbcSetup.innerBound a s n k
end Arithmetic2.CurveHeights2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.CurveHeights2
open Assembly

section
open CoreLib CoreLib.NSAbsFinEq E E.Lifting

theorem neZero_mulPow (T : Problem) (eq45 : T.V → ℝ) (s : JetTheory.ZeroZero2) (m : ℕ) (J : ℝ) (hyp : NSAbsSomeEq.LeLe T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k) (tendstoAtTop : liftBound T.n m ≤ J) :
    NeZeroImpLogPlusLe T eq45 s m (mulPowDefEqAdd m) J :=
  neZero13 zeroLt31 (liftsImp @lifts_hold) hyp hl tendstoAtTop le_rfl
end

section
open CoreLib CoreLib.NSAbsFinEq E

theorem leImp_one_div_liftBound (T : Problem) (eq45 : T.V → ℝ) (c E : ℕ) (wf : T.WellFormed) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : MemRulesMul T eq45 (1 / E)) :
    LeImpNe T eq45 (1 / E) (liftBound T.n (addOneMul4 c T.n E T.k)) (mulPowDefEqAdd (addOneMul4 c T.n E T.k)) := by
  intro J tendstoAtTop M hM h6
  obtain ⟨s, h8, x2, geZeroInv, sF, field133⟩ := transfer_holds T.dep T.n c E wf.ne wf.dep hc hE
  have h9 : 4 ≤ transferBound c T.n E := by
    have pos : 0 < transferBound c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold addOneMul4 at tendstoAtTop ⊢
  generalize transferBound c T.n E = F at *
  have h10 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have h11 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h10
  generalize (1 : ℝ) / E = e at *
  have h14 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h15 : (4 : ℝ) ≤ F := by exact_mod_cast h9
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h16 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have mvPolynomialFinSection : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have h17 : 0 ≤ J := (Nat.cast_nonneg _).trans tendstoAtTop
  obtain ⟨q, hq, x3, x4, hy⟩ :=
    neZero_mulPow (rulesEqMap e T) (fun v => (1 - e) * eq45 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨rulesEq_wellFormed wf he h11 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), h8.trans mvPolynomialFinSection, x2, geZeroInv,
      sF.trans (mul_le_mul_of_nonneg_right mvPolynomialFinSection s.zero_lt20.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact zero_le_one_sub he h11 (sp r hr).1 (sp r hr).2.1)
    tendstoAtTop M hM (h6.trans (mul_le_mul_of_nonneg_right (by linarith) h17))
  refine ⟨q, hq, x3, x4, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, x5, ex, un, h18, x6, rules⟩ := hy y a (zeroEq_rulesEq hV)
  have σ1 : 1 ≤ σ := by linarith
  have h19 := s.zero_lt20
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h18) h19.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) geZeroInv
  refine ⟨p, hp, (1 - e) * (s.N * σ), x5, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h18).trans ((le_self_pow₀ σ1 (by norm_num)).trans x6)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans x6
  · have law := field133 p W ζ σ X y' T.k wf.card.2.2 ex un h18 x6
    refine ⟨_, law, memRules_eq_gt_mul he h11 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h14, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end Arithmetic2.CurveHeights2
