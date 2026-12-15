import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.MonomialOneMemVanishAtDepIndWt

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable [Pred13]

section arith

private theorem le99 (k : ℕ) : 2 ≤ Pred13.sz k := by have := Pred13.le24 k; omega

private theorem mul_pow_le5 (k : ℕ) : 36 * k ^ 3 ≤ Pred13.sz k := by have := Pred13.le24 k; omega

private theorem zero_lt21 (k : ℕ) : (0 : ℝ) < Pred13.sz k := by
  have := le99 k
  exact_mod_cast (show 0 < Pred13.sz k by omega)

private theorem mul_div_le_oneDiv {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / Pred13.sz k ≤ NSAux11.oneDivMul2
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ Pred13.sz k := by exact_mod_cast mul_pow_le5 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have x2 := zero_lt21 k
  have h6 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [NSAux11.oneDivMul2, div_le_div_iff₀ x2 h6]
  nlinarith

private theorem zero_lt_eqZero3 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < NSAux11.eqZeroOneMul k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < NSAux11.powAddDefEqZeroEq k := by unfold NSAux11.powAddDefEqZeroEq; positivity
  have he : 0 < NSAux11.oneDivMul2 k := by unfold NSAux11.oneDivMul2; positivity
  have hc : 0 < NSAux11.eqZeroOneDivMul k s 1 := by
    unfold NSAux11.eqZeroOneDivMul
    rw [if_neg one_ne_zero]
    positivity
  unfold NSAux11.eqZeroOneMul
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem maxOne_le_one (x : ImpFinImpFinMul ι φ s k) (l : ι) : (maxOneGe x l : ℝ) ≤ 1 :=
    by
  have h2 := le99 k
  have hx : (x.1 l : ℕ) < Pred13.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ Pred13.sz k := max_le h2 hx.le
  simp only [maxOneGe, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (zero_lt21 k)]
  exact_mod_cast hle

private theorem le_one16 (x : ImpFinImpFinMul ι φ s k) (l : NSAux11.Struct16 ι κ φ s) :
    (fn96 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact maxOne_le_one x l
  · simp [fn96]
  · simp [fn96]
  · exact maxOne_le_one x l
  · simp [fn96]

private theorem memFilter_inl_eq_maxOne (x : ImpFinImpFinMul ι φ s k) (i : Fin s) (l : ι) : (memFilterEqZero κ x i
    (.inl l) : ℝ) = maxOneGe x l := by
  have hT : (Sum.inl l : NSAux11.Struct16 ι κ φ s) ∈ NSAux11.filterEqGtAbsInr κ i :=
      by simp [NSAux11.filterEqGtAbsInr]
  simp only [memFilterEqZero, hT, ↓reduceIte]
  rfl

private theorem memFilter_le_indWt_filterEq (x : ImpFinImpFinMul ι φ s k) (i : Fin s) (l : NSAux11.Struct16 ι κ φ s) :
    (memFilterEqZero κ x i l : ℝ) ≤ indWt (NSAux11.filterEqGtAbsInr κ i) l := by
  by_cases h : l ∈ NSAux11.filterEqGtAbsInr κ i
  · simp only [memFilterEqZero, indWt, h, ↓reduceIte]
    exact le_one16 x l
  · simp [memFilterEqZero, indWt, h]

private theorem wdeg_eq_gt_add_eq_wdeg_add {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : Mon dep) :
    wdeg p (fun l => τ l + c) b = wdeg p τ b + c * wdeg p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb =>
    rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, ha, hb]; ring
  | single v e =>
    simp only [wdeg, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem injective_inlOne_eq2 : Function.Injective (NSAux11.inlOneDefFactPrime (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : VarT (NSAux11.absInrInl ι κ φ n s) => u.1) h
  simp only [NSAux11.inlOneDefFactPrime, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem wdeg_mapDomain_inlOne_eq (ω : NSAux11.Struct16 ι κ φ s → ℝ) (b : Mon (fun _ : ι => n)) :
    wdeg p ω (Finsupp.mapDomain (NSAux11.inlOneDefFactPrime (κ := κ) (φ := φ) (s := s) n) b) = wdeg p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb => rw [Finsupp.mapDomain_add, wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [wdeg, Finsupp.weight_single]
    rfl

private theorem renameInl_eq_mem_wtLE_absInr_fbar {ω : NSAux11.Struct16 ι κ φ s → ℝ} {γ : ℝ} {P : Alg (ModP.Fbar p)
    (fun _ : ι => n)}
    (h : P ∈ wtLE p _ (ModP.Fbar p) (fun l => ω (.inl l)) γ) :
    NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n P ∈ wtLE p (NSAux11.absInrInl ι κ φ n s)
        (ModP.Fbar p) ω γ := by
  classical
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  change a ∈ (rename (NSAux11.inlOneDefFactPrime (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injective_inlOne_eq2] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [wdeg_mapDomain_inlOne_eq]
  exact mem_wtLE_dep_iff.1 h b hb

private theorem prod_mem_wtLE_dep_sum_mem {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → Alg K dep), (∀ a, Q a ∈ wtLE p dep K ω γ) → ∏ a, Q a ∈ wtLE p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_wtLE_dep_add (h 0) (prod_mem_wtLE_dep_sum_mem m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem fintypeCard2 : FintypeCardLe := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N x2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h6 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, x3⟩ := x2
  have h8 : 0 ≤ oneDivVariable x i := by unfold oneDivVariable; positivity
  have x4 := mul_div_le_oneDiv hk
  have he : 0 ≤ NSAux11.oneDivMul2 k := by unfold NSAux11.oneDivMul2; positivity
  have hfac : ∀ a, NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      wtLE p (NSAux11.absInrInl ι κ φ n s) (ModP.Fbar p) (fun l => (memFilterEqZero κ x i l : ℝ))
              (oneDivVariable x i) := by
    intro a
    apply renameInl_eq_mem_wtLE_absInr_fbar
    refine mem_wtLE_dep_iff.2 fun b hb => ?_
    have h1 : wdeg p 1 b ≤ k := mem_wtLE_dep_iff.1 (hP a).1 b hb
    have h2 : wdeg p τ b ≤ γ i := mem_wtLE_dep_iff.1 (hP a).2 b hb
    have hc : 0 ≤ NSAux11.oneDivMul2 k / k + 3 / Pred13.sz k :=
        by unfold NSAux11.oneDivMul2; positivity
    have h3 : (NSAux11.oneDivMul2 k / k + 3 / Pred13.sz k) * wdeg p 1 b ≤ (NSAux11.oneDivMul2 k / k +
        3 / Pred13.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h9 : NSAux11.oneDivMul2 k / k * k = NSAux11.oneDivMul2 k := by field_simp
    have h10 : 3 / (Pred13.sz k : ℝ) * k = 3 * k / Pred13.sz k := by ring
    have h4 : (NSAux11.oneDivMul2 k / k + 3 / Pred13.sz k) * k = NSAux11.oneDivMul2 k + 3 * k /
        Pred13.sz k := by rw [add_mul, h9, h10]
    have h5 := x3 i
    have key : wdeg p
        (fun l => τ l + (NSAux11.oneDivMul2 k / k + 3 / Pred13.sz k)) b ≤ oneDivVariable x i := by
      rw [wdeg_eq_gt_add_eq_wdeg_add]
      linarith
    refine (wdeg_le_wdeg2 (fun l => ?_) b).trans key
    show (memFilterEqZero κ x i (.inl l) : ℝ) ≤ _
    rw [memFilter_inl_eq_maxOne]
    linarith [(hfτ l).2]
  have x5 := prod_mem_wtLE_dep_sum_mem m
      (fun a => NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := NSAevalSubZero.mem_wtLE_dep7 (memFilter_le_indWt_filterEq (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_wtLE_dep_add x5 hR'
  have hθ := zero_lt_eqZero3 s hk
  have h11 : 0 < N := lt_of_lt_of_le (zero_lt21 k) hN
  have x6 := mul_le_mul_of_nonneg_right hm h8
  have x7 := mul_pos hθ h11
  refine mem_wtLT_dep_iff.2 fun a ha => ?_
  have hd := mem_wtLE_dep_iff.1 hmul a ha
  unfold NSAux11.eqZeroMulAdd
  nlinarith

end ExplicitBounds2.NSFactPrimeLt
