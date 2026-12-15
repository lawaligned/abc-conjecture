import Arithmetic.E.Lifting.Lifts

open Filter
open scoped NNReal
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP CoreLib.JetTheory MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPowDefDef)
open Arithmetic2.E.NSIsUniformP (ExistsImpGeZero Pred6 ImpGeLowZero ExistsEqvAnd)

namespace DefPredImpDefGlobal

variable [K : Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]

theorem add14 (num : NSIsUniformP.DefPredImpPrimeWindowLeSum) (zero : NSIsUniformP.DefGlobalSystemDegreeFnPredImpGe) (succ : NSIsUniformP.DefGlobalSystemDegreeFn9)
    (small : NSIsUniformP.DefGlobalSystemDegreeFn6) (𝒮 : Arithmetic2.NSDef.fn2 A n 10 s) (hA : d.Struct65 C) (adm : Pred6 n 6 s)
    (h6 : ∀ p, ExistsImpGeZero (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : Omega → ℤ) (hV : Pred4 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.fn65 n 10 (ex n j)) :
    ∃ y, IsRat d y (fn284 s + 1) (s.lam ^ 256) ∧ Arithmetic2.NSDef.Eq20 𝒮 (invPowDefDef s 6) (invPowDefDef s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.aux494 s adm.ok
  have e : ((s.eq24 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : ImpGeZeroImpOmega (𝒮 p).W) (L : Zero4 D (Arithmetic2.NSDef.invPow s) s.eq24), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact h6 p
  choose D L link using low
  let T : ImpGeLowZero 6 𝒮 := ⟨D, L, fun p => (zero_zero (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → ExistsEqvAnd d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end DefPredImpDefGlobal

theorem defPred4 : DefPredImpDefGlobal := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h6 j hj z hz hz'
  have facts := Arithmetic2.NSDef.of_abs_iff.1 ((Arithmetic2.NSDef.predImp_of_abs_omega (n := n) hA (le_refl 10)).and
    ((Arithmetic2.NSDef.pred_of_abs_omega n (C₀ := 10) (by omega)).and ((Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n (C₀ := 10) (by omega)).and
    ((Arithmetic2.NSDef.mul_lamInv_one_le_invPow 1 6 (Arithmetic2.NSDef.le204 (by norm_num)) (by have := adm.exponent; omega)).and
    (Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and.and (Arithmetic2.NSDef.le269 1 (Arithmetic2.NSDef.le204 (by norm_num)))))))) s adm.ok
  obtain ⟨h8, fn218, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, tendstoAtTop⟩ := facts
  have hL := pred_toInt (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.eqEq16 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) tendstoAtTop])) (one_le_pow₀ tendstoAtTop)) hbase
  have size : Real.exp z ≤ s.fn65 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logDefFilter n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.eqEq16 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logDefFilter, Real.exp_log (by linarith)]
      _ ≤ (s.eqEq16 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := DefPredImpDefGlobal.add14 num zero succ small 𝒮 hA adm h6 hj _ (fn218 z _ hz hL)
    fun ω => (abs_toInt_abs_le (by linarith) 0 ω).trans size
  exact h8 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvIs3 j hj).eqv, (𝒮 p).T.field126 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end Arithmetic2.E.Lifting
