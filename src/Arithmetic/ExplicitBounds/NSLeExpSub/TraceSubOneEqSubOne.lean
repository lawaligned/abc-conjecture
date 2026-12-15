import Arithmetic.ExplicitBounds.NSLeExpSub.SubOneSubLtOutPrime

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

section Sec101

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [Struct69 k F] in
private theorem existsFin_eq2 {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : existsFinImp p y h = c := by
  unfold existsFinImp
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [Struct69 k F] in
private theorem trace_pow_eq_trace {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem trace_subOne_eq_subOne {x : F} (hx : TranscendentalAndIsSeparable k x) [Struct69 k k⟮x⟯] (w : k⟮x⟯)
    (hwK : TranscendentalAndIsSeparable k w) (t3 : TranscendentalAndIsSeparable k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (subOneSub_lt p (w : F) h) = subOneSub_lt p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := eq_sum_fin_pow p t3 h
  have hcx : existsFinImp p (w : F) h = c :=
    existsFin_eq2 p (eq_sum_fin_pow p t3 h) hc
  have h6 : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p,
      Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_pow_eq_trace, mul_comm]
  have hu := eq_sum_fin_pow p hwK (Algebra.trace k⟮x⟯ F h)
  unfold subOneSub_lt
  rw [existsFin_eq2 p hu h6, hcx]

end Sec101

end ExplicitBounds2.NSLeExpSub
