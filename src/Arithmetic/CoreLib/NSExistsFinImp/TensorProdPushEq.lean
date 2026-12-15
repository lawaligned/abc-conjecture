module

public import Arithmetic.CoreLib.NSExistsFinImp.SingleOneSub

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

namespace NSExistsFinImp

def ZeroLtImpFintypeDecidableEq (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (NS3 → Q) → ℚ) (τ : structImpFinImpFin (2 * m * h) k)
    (μ : Struct63 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : ImpZeroImp (Pred59 m)) (σ : ℝ), NeImpLe F.d →
    (∀ α, F.val (defSumLogStruct (L 0) (target α)) ≤ σ) →
    F.val (defSumLogStruct (fn246 L τ) fun e => eqOne2 (oneDivNatDef e)) + h * k * q * Real.log (Fintype.card Q) * trueFalseAdd F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev structImpFin (g k : ℕ) := {p : structImpFinImpFin g k × (Struct63 g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def theorem2 {g k : ℕ} (p : structImpFin g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_struct_eq_pow (g : ℕ) : Fintype.card (Struct63 g) = g ^ 2 := by simp

theorem theorem_le_mul_pow {g k : ℕ} (p : structImpFin g k) : theorem2 p ≤ k * g ^ 2 := by
  have : theorem2 p ≤ ∑ _s : Struct63 g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, card_struct_eq_pow, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def tensorProdPushEq (q : ℕ) (B : (LabelledNetwork (2 * m * h) → Fin k → Q) → ℚ) :
    (Pred59 m → (LabelledNetwork (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorProd (push (fun e => eqOne2 (oneDivNatDef e)) B) (fn264 m (Fin (h * k * q) → Q))

noncomputable def mulPowSub (ε : ℝ) (q : ℕ) (p : structImpFin (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - theorem2 p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem zero_le_mulPow (hε : 0 ≤ ε) (p : structImpFin (2 * m * h) k) : 0 ≤ mulPowSub ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - theorem2 p := sub_nonneg.2 (by exact_mod_cast theorem_le_mul_pow p)
  unfold mulPowSub
  positivity

theorem defSum_tensorProd_le_defSum [Nonempty Q] (F : ImpZeroImp (Pred59 m)) (B : (LabelledNetwork (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (defSumLogStruct (tensorProdPushEq q B) id) ≤
      F.val (defSumLogStruct B fun e => eqOne2 (oneDivNatDef e)) + h * k * q * Real.log (Fintype.card Q) * trueFalseAdd F.d := by
  refine (F.le_add14 _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [defSum_eq_trueFalse_mul]
  simp [mul_comm]

theorem sum_log_le_pow {g : ℕ} (μ : Struct63 g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : Struct63 g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, card_struct_eq_pow, nsmul_eq_mul, Nat.cast_pow] at this

theorem defSum_tensorProd_one_le [Nonempty Q] (hb : ZeroLtImpFintypeDecidableEq ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (NS3 → Q) → ℚ) (p : structImpFin (2 * m * h) k)
    (F : ImpZeroImp (Pred59 m)) (σ : ℝ) (hF : NeImpLe F.d) (hσ : ∀ α, F.val (defSumLogStruct (L 0) (target α)) ≤ σ) :
    F.val (defSumLogStruct (tensorProdPushEq q (fn246 L p.1.1)) id) ≤
      theorem2 p / (2 * m * h : ℕ) * σ + mulPowSub ε q p * Real.log (Fintype.card Q) := by
  refine (defSum_tensorProd_le_defSum F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have x2 := sum_log_le_pow (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← theorem2, mulPowSub]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (theorem2 p * σ + (k * g ^ 2 - theorem2 p) * (4 * u) + 4 * names) / g =
      theorem2 p / g * σ + (k * g ^ 2 - theorem2 p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem defSum_le_mul_mul [Nonempty Q] (hb : ZeroLtImpFintypeDecidableEq ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (NS3 → Q) → ℚ) {D : (NS3 → Q) → ℚ}
    (hD : ∀ (F : ImpZeroImp (Pred59 m)) y, F.val (defSumLogStruct (L 0) y) ≤ F.val (defSumLogStruct D y)) (p : structImpFin (2 * m * h) k)
    (F : ImpZeroImp (Pred59 m)) :
    F.val (defSumLogStruct (tensorProdPushEq q (fn246 L p.1.1)) id) ≤ theorem2 p / (2 * m * h : ℕ) * F.val (defSumLogStruct (eq5 m D) id) +
      mulPowSub ε q p * F.val (defSumLogStruct (fn41 (absOneNeAnd m) distToLpOne (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.aux112 (zero_lt_distTo hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := zero_le_mulPow (q := q) hε p
  have x2 := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (defSumLogStruct (tensorProdPushEq q (fn246 L p.1.1)) id) ≤
      theorem2 p / (2 * m * h : ℕ) * F.val (defSumLogStruct (eq5 m D) id) + mulPowSub ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := neImp_rescaleBy_inv_inv_nonneg F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (zero_lt_distTo hm e he).le)
    have := defSum_tensorProd_one_le hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (defSum_target_le_defSum _ D α)
    rw [ImpZeroImp.rescaleBy_eq_mul, ImpZeroImp.rescaleBy_eq_mul, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => theorem2 p / (2 * m * h : ℕ) * F.val (defSumLogStruct (eq5 m D) id) +
      mulPowSub ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (theorem2 p / (2 * m * h : ℕ) *
        F.val (defSumLogStruct (eq5 m D) id) + mulPowSub ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end NSExistsFinImp

end CoreLib
