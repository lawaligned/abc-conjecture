import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtDep
import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtLamDef
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemZero

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2 Arithmetic2.E
open Arithmetic2.G (Struct4)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms one_le_numAtoms)

def fn29 {ι V : Type} (q : ℕ) (f3 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (f3 l - e v l)

private theorem length_le_map_sum {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem zeroLt_dep_and_length {A : GlobalSystem} {d : DegreeFn A} {T : Arithmetic2.Problem} {K : LevelDefImp d
    T.n}
    {s : JetTheory.ZeroZero2} {m : ℕ} (hyp : NSNumAtomsFoldr.WellFormedLeOne T s m) (hQ : K.Q = 100 * m ^ 3) :
    ZeroLtDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.wellFormed.card
  have hm : 0 < m := hk.2.2.trans_le hyp.le17
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have h6 : T.k ≤ K.Q := hyp.le17.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.wellFormed.dep, hyp.leOne2, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (Struct4 T.dep) ≤ Fintype.card T.ι * T.n :=
          NSNumAtomsFoldr.card_struct_le_card T.dep T.n fun l => (hyp.wellFormed.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.le17) (hk.2.1.trans hyp.le17)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => numAtoms (r.K T.o)).sum :=
          length_le_map_sum _ _ fun r _ => one_le_numAtoms _
      _ ≤ T.k := hyp.wellFormed.size
      _ ≤ K.Q := h6
  · have h8 := hyp.wellFormed.rule r hr
    have hK := h8.2.1
    unfold Rule.K at hK
    rw [Term.foldrSup_allAtoms_allAtoms_allAtoms] at hK
    have hc : (Constraint.c r.ω r.γ : Arithmetic2.Constraint T.ι T.V).IsValid T.k :=
      ((Term.atom_allAtoms_iff _ _).1 hK.1).1
    have hS : (Constraint.t r.z r.T r.θ : Arithmetic2.Constraint T.ι T.V).IsValid T.k :=
      (Term.atom_allAtoms_iff _ _).1 (by simpa only [Rule.S] using h8.1)
    simp only [Constraint.IsValid] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h9 := h8.2.2 f hf
    have ht : (Constraint.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic2.Constraint T.ι T.V).IsValid T.k :=
      ((NSNumAtomsFoldr.problemWell2 T hyp.wellFormed r hr).2 f hf).2
    simp only [Constraint.IsValid] at ht
    have h10 : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h6
    refine ⟨h9.1, mul_nonneg h9.2 s.zero_lt20.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.le21 h9.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem le_imp_and_pred {A : GlobalSystem} {d : DegreeFn A} (T : Arithmetic2.Problem) {K : LevelDefImp d T.n}
    (a : PrimesFrameDep K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.LeZeroLt) (hQ' : K.Q ^ 12 ≤ Q') (fn94 : ZeroEqZero T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.imp6 l) ∧ (∀ v, a.Pred6 (fn29 a.q a.imp6 y e v)) ∧
      fn29 a.q a.imp6 y e T.o = 0 ∧
      ∀ v ∈ T.small, ExistsImpAbs K a.q a.imp6 (fn29 a.q a.imp6 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have h6 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have h8 : (0 : ℝ) < Q' := (h.zero_lt_pow3 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : Arithmetic2.logPlus (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ h8]
      linarith [(fn94.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.zero_lt24.le (h.zero_lt_pow3 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (Arithmetic2.logPlus (y v l)) := by
          rw [Arithmetic2.logPlus, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h6]
  have he : ∀ v l, e v l ≤ a.imp6 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (fn94.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.imp6 l * Real.log q := (a.mulLeImp l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.zero_lt24.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.imp6 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [fn29, fn94.zero], fun v hs => ?_⟩
  · calc |((fn29 a.q a.imp6 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.imp6 l - e v l) := by
          simp [fn29, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.imp6 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.imp6 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := fn94.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [fn29, h0]⟩

end ExplicitBounds2.ZeroZero2
