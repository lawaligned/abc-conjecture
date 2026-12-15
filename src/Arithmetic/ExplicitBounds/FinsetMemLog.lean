import Arithmetic.ExplicitBounds.MaxDefMulPow

noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone CoreLib.JetTheory.NSAddFintypeLam

open Classical in
def FinsetMemLog {A : GlobalSystem} (d : DegreeFn A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      ModP.CombFintypeImp (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      ModP.upperEnd ((Real.log J)⁻¹ ^ 2) l ≤ ModP.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ModP.CombFintypeImp (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').FinOmegaImp ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : Omega → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        ModP.Pred45 J z L →
        ∃ (y : A.M.F) (fn136 : Finset ℕ), A.RangeStepFinite y ∧ y.average = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ModP.lo ((Real.log J)⁻¹ ^ 2) l *
            ModP.logRatio ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (fn136.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ fn136 → ∀ (E : Omega → ZMod ((p : ℕ) ^ n)) (I : Finset CoordIdx),
            IsUniform E → VarT.Supported (Setoid.ker E) I → VarT.Supported (Setoid.ker L) I →
            ModP.prOfImpFinSize I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.pushforwardEqRes p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem ScaleStructLogLe.scale_eq_and_field {A : GlobalSystem} (d : DegreeFn A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.Struct65 c₀) (tendstoAtTop : LogLeAnd n b C c₀ J (Real.log J))
    (hL : FinsetMemLog d (fun p _ _ _ 𝒥 => JetTheory.NonemptyImpMem (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : ScaleStructLogLe d n, W.scale = J ∧ W.field56 = b ∧ W.field55 = C ∧
      W.field105 = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans tendstoAtTop.leAndMul.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) tendstoAtTop.le16
  obtain ⟨hη, x2⟩ := zero_invPow_and_invPow_one (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have h6 : 3 * invPow J < 1 - 1 / 2 := by
    have : invPow J ≤ 1 / 400 := by
      rw [invPow, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := field24 (1 / 2) (invPow J) (Real.log J ^ b)
  have mem := div_le_and_upperEnd le_rfl hθ hη x2 hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, x3, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (upperEnd_le le_rfl hη x2 hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [tendstoAtTop.le12]) (by norm_num)
    nlinarith [tendstoAtTop.powMulAddLe, tendstoAtTop.le12]
  choose ζ' field38 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    addFintype2 (x3 P h.1 h.2).2 hη.le (field_nonempty le_rfl hθ hη x2 hpos h6)
      (window_subset_iooDiv le_rfl hθ hη x2 low (high.trans h.1)) (field_card_mul_logRatio le_rfl hθ hη x2)
      (lam := fn289 b J) fun l hl => (mem l hl).2.trans pow_le5
  let ζ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then eq21 (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have leMemField : LeMemZeroLt d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (field_card_le_div le_rfl hθ hη x2).trans_eq ?_, 𝒥, fun P h h' => ⟨(x3 P h h').1, ?_⟩, lifts⟩
    · rw [invPow, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, tendstoAtTop, ζ, ξ, leMemField, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (field38 P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end ExplicitBounds2
