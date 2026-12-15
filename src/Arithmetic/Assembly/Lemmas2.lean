import Arithmetic.ExplicitBounds.LogPlusEvalLeAdd
import Arithmetic.ExplicitBounds.ZeroZero.EvalValueEqMap
import Arithmetic.ExplicitBounds.ZeroZero.ExistsEqOfExistsPrimesFrame
import Arithmetic.ExplicitBounds.ZeroZero.ZModPowIsUniformEq
import Arithmetic.ExplicitBounds.ZeroZero.NonemptyRepStruct
import Arithmetic.ExplicitBounds.ZeroZero.IsUniformEqGtAbsFalse
import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtDepAndLength
import Arithmetic.ExplicitBounds.ZeroZero.Lemmas
import Arithmetic.ExplicitBounds.ZeroZero.ZeroLeSumTotalAnd
import Arithmetic.ExplicitBounds.ZeroZero.MulExpLePow
import Arithmetic.ExplicitBounds.ZeroZero.AddOneAddLam
import Arithmetic.Criterion
import Arithmetic.E.NSAbsSomeEq.ValLatticePredImp
import Arithmetic.Assembly.WellFormed
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2.E
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms numAtoms_map_eq_numAtoms)

def NeZeroImp3 (T : Problem) (s : JetTheory.ZeroZero2) (m Q : ℕ) (J : ℝ) (𝒲 : List (Term (NSAbsSomeEq.Pred7 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic2.logPlus M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic2.E.ZeroEqZero T Q J q y e →
    ∃ L : NSAbsSomeEq.ValLatticePredImp T s m (fun v l => Arithmetic2.logPlus (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ModP.ModPSystem p) (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ)
          (E : G.bool T.dep → ModP.Omega → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ JetTheory.Struct18 ζ (σ ^ 2) ∧
          ModP.IsUniform (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic2.E.PowMulModEq q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.MemAbsEval T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : GlobalSystem} {d : DegreeFn A} {T : Problem} {s : JetTheory.ZeroZero2} {m Q' : ℕ} {𝒲 : List (Term (NSAbsSomeEq.Pred7 T))}

theorem neZero9 (K : ExplicitBounds2.ZeroZero2.LevelDefImp d T.n) (hK : K.LeZeroLevelDefDef) (hT : NSAbsSomeEq.LeLe T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.AllAtoms (NSAbsSomeEq.Pred7.IsValid T m)) (hsum : (𝒲.map numAtoms).sum ≤ 35 * m ^ 3) :
    NeZeroImp3 T s m Q' K.J 𝒲 := by
  have hN : K.LeZeroLt := hK.leZero3
  obtain ⟨x2, hlen, -⟩ := ExplicitBounds2.ZeroZero2.zeroLt_dep_and_length (K := K) (wellFormed2 hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.oneLeMul
    norm_num [h0] at this
  have h6 : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM x3
  have h8 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (ExplicitBounds2.abs_le_exp2 x3).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h6) hN.zero_lt24.le))
  obtain ⟨a, haM, x4⟩ := hK.existsEq_of_exists_primesFrame x2 (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM h8
  refine ⟨a.q, a.q.2, haM, (hN.field147 a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := ExplicitBounds2.ZeroZero2.le_imp_and_pred T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.nonempty_repStruct hK x2
  obtain ⟨L, hL⟩ := V.eval_value_eq_map T s m Q' y e hK (wellFormed2 hT) hQ hQ' hy fun r hr =>
    x4 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨eqCarrierEqValueEq L, ?_⟩
  let g : NSAbsSomeEq.Pred7 T → G.StructImpGeZero T.dep (T.ι → ℤ) :=
    G.StructImpGeZero.map fun v : NSAbsSomeEq.WittPt T => ExplicitBounds2.ZeroZero2.fn29 a.q a.imp6 y e v.1
  have h9 : ∀ x ∈ 𝒲.map (·.map g), x.AllAtoms a.PredAndLeOne := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact Term.AllAtoms.aux35 (q := fun i => a.PredAndLeOne (g i)) (fun i hi => (Term.atom_allAtoms_iff _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have h10 : ((𝒲.map (·.map g)).map numAtoms).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, numAtoms_map_eq_numAtoms, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h11, h14, h15, E, hE, x5⟩ :=
    V.zMod_pow_isUniform_eq hN x2 (𝒲.map (·.map g)) M h9 h10 hM h8
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => h14 (Subtype.ext hq.symm)
  have hσ := hN.div_mul_lamDef_le
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.field128 P, K.sqrtDefEq,
    ExplicitBounds2.ZeroZero2.absFalseEqGtEq a.q a.imp6 0 E, ?_, ?_,
    ExplicitBounds2.ZeroZero2.isUniform_eq_gt_absFalse2 a.imp6 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact h14 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact h15 hd
  · rw [hN.sqrtDef_pow_eq]
    exact K.level.isExact P h11
  · have h2 : 100 * (K.Q : ℝ) ≤ K.lamDefEq := by
      simpa using (hN.mul_pow_le_pow2 (i := 1) (j := 60) (by norm_num)).trans hN.powLeLamDef
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h6
    linarith [hσ.1, hN.zero_lt26]
  · calc K.sqrtDefEq ^ 3 ≤ K.lamDefEq ^ 3 :=
          pow_le_pow_left₀ hN.zero_lt_sqrtDef.le (by linarith [hσ.2, hN.zero_lt_lamDef]) 3
      _ ≤ _ := (hN.field147 P h11).1
  · intro y' hy' x hx
    have h16 : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.absEqGt T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (ExplicitBounds2.ZeroZero2.absFalseEqGtEq a.q a.imp6 0 E) =
          ExplicitBounds2.ZeroZero2.absFalseEqGtEq a.q a.imp6 (ExplicitBounds2.ZeroZero2.fn29 a.q a.imp6 y e v) E :=
      fun v => ExplicitBounds2.ZeroZero2.absEq_dep_absFalse_zero a.imp6 _ E hunit _ fun l =>
        h16 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h17 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h18 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.zero_lt_pow3 4) (by positivity), h17]
      nlinarith [mul_le_mul_of_nonneg_left h18 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (x5 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.absFalseDepStep i.y i.s i.t (i.β * K.sqrtDefEq) P E) =
        (x.map (G.StructImpGeZero.map fun v : NSAbsSomeEq.WittPt T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.absEqStepMul (K.level.field128 P) (ExplicitBounds2.ZeroZero2.absFalseEqGtEq a.q a.imp6 0 E) K.sqrtDefEq) := by
      rw [Term.map_eval_eq_eval_map, Term.map_eval_eq_eval_map]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.field128 P F (G.wt T.dep i.s i.t)).step (i.β * K.sqrtDefEq))
        (hfr i.y.1).symm
    rw [numAtoms_map_eq_numAtoms] at hb
    have hL' : ModularVal.val (x.eval (eqCarrierEqValueEq L).val) =
        ModularVal.val ((x.map g).eval V.moveRepStep) := hL x
    rwa [hL', ← h2]

theorem neZero10 {S : ExplicitBounds2.FinsetPrimesMem d T.n} {b C : ℕ} {J t : ℝ} (pre : ExplicitBounds2.ZeroZero2.NumLogLeLe S b C J t (100 * m ^ 3))
    (hT : NSAbsSomeEq.LeLe T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.AllAtoms (NSAbsSomeEq.Pred7.IsValid T m))
    (hsum : (𝒲.map numAtoms).sum ≤ 35 * m ^ 3) : NeZeroImp3 T s m Q' J 𝒲 :=
  neZero9 (ExplicitBounds2.ZeroZero2.levelEqPow S b J t (100 * m ^ 3))
    ⟨pre.leZero3, pre.fintypeDecidable3, pre.fintypeDecidable2, pre.fintypeDecidable4⟩
    hT rfl tol hw hsum

end Arithmetic2.Assembly
