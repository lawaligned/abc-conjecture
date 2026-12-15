module
public import Arithmetic.CoreLib.JetTheory.SumMemUpperEndPowSub
public import Arithmetic.CoreLib.NSAbsFinEq.LogPowLePow
public import Arithmetic.CoreLib.NSAbsFinEq.DivLeAndUpperEnd
import Arithmetic.CoreLib.NSAbsFinEq.EqComb

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAddFintypeLam
open NSAbsFinEq NSAbsFinEq.NSEq21 ModP

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (h6 : η < 1 / 4)
include hη h6

theorem logRatio_le : logRatio η ≤ η := by linarith [Real.add_one_le_exp (logRatio η), NSAddFintype.exp_logRatio_le_one hη h6]

theorem mul_logRatio_le_upperEnd (hx : 0 < x) : lo η x * logRatio η ≤ upperEnd η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (NSAddFintype.zero_lt12 h6 hx).le).trans_eq ?_
  rw [lo, upperEnd, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem upperEnd_le_mul (hx : 0 < x) : upperEnd η x ≤ (1 + η) * lo η x := by
  rw [lo, upperEnd, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem sum_mem_mul_logRatio (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * logRatio η ≤ sumMemUpperEnd η Λ ∧ sumMemUpperEnd η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * logRatio η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mul_logRatio_le_upperEnd hη h6 (hΛ l hl),
    Finset.sum_le_sum fun l hl => (NSAddFintype.upperEnd_sub_le_one hη h6 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_mem_pow_mul (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * logRatio η ≤ sumMemUpperEndPowSub η Λ ∧ sumMemUpperEndPowSub η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * logRatio η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := NSAddFintype.zero_lt12 h6 (hΛ l hl)
    have le := NSAddFintype.le_upperEnd hη (hΛ l hl)
    rw [show (upperEnd η l ^ 2 - lo η l ^ 2) / 2 = (upperEnd η l + lo η l) / 2 * (upperEnd η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (mul_logRatio_le_upperEnd hη h6 (hΛ l hl)) (mul_nonneg pos.le (NSAddFintype.zero_le_logRatio hη h6))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [upperEnd_le_mul hη h6 (hΛ l hl)])
      (NSAddFintype.upperEnd_sub_le_one hη h6 (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendsto_eq_gt_div2 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + invPow J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendsto_invPow_atTop_zero.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J tendstoAtTop => ?_) (h.mono fun J tendstoAtTop => ?_)
  · exact div_le_div_of_nonneg_right tendstoAtTop.1 (hl J)
  · exact (div_le_div_of_nonneg_right tendstoAtTop.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (h6 : η < 1 / 4)
include h0 h1 hη h6

theorem field_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (field24 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := abs_sum_mem_field h0 h1 hη h6 hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem window_subset_iooDiv (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ field24 θ η L, window η l ⊆ iooDivDef p := by
  intro l hl
  obtain ⟨low, high⟩ := div_le_and_upperEnd h0 h1 hη h6 (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem field_card_mul_logRatio : (field24 θ η L).card * logRatio η ≤ 2 :=
  (mul_le_mul (field_card_le_div h0 h1 hη h6) (logRatio_le hη h6) (NSAddFintype.zero_le_logRatio hη h6) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure AddFintypeLamStruct {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : Struct71 W n) : Prop where
  addFintype : AddFintypeDecidableEq ζ' (sumMemUpperEndPowSub η Λ) (sumMemUpperEnd η Λ) lam
  exact : Struct18 ζ' (sumMemUpperEndPowSub η Λ)
  imp2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniform (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem AddFintypeLamStruct.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ field47 ξ : Struct71 W n} (h : AddFintypeLamStruct η Λ lam ζ' ζ) (e' : @field47 = @ζ') (e : @ξ = @ζ) : AddFintypeLamStruct η Λ lam field47 ξ := by
  subst e' e
  exact h

theorem addFintype2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : CombFintypeImp W n η Λ} (h : NonemptyImpMem 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, window η l ⊆ iooDivDef p)
    (card : Λ.card * logRatio η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, upperEnd η l ≤ lam) : ∃ ζ', AddFintypeLamStruct η Λ lam ζ' (eq21 𝒥) := by
  obtain ⟨ζ', addFintype, exact, imp2⟩ := h ne sub lam hl
  refine ⟨ζ', addFintype, exact, fun E a hE => le_of_sq_le_sq ((imp2 E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem struct_eq_res_le {A : GlobalSystem} {d : DegreeFn A} (hB : LeImpExists d fun p _ _ _ 𝒥 => NonemptyImpMem (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, LeMemZeroLt d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AddFintypeLamStruct (invPow J) (Λ J) (fn289 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => pow2 J (Λ J) / (fn289 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => sumMemInvPowMulLogRatio J (Λ J) / fn289 b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => field24 θ (invPow J) (Real.log J ^ b)
  have field167 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * invPow J < 1 - θ :=
    (tendsto_invPow_atTop_zero.const_mul 3).eventually_lt_const (by linarith)
  have leMemField : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n, LeMemZeroLt d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AddFintypeLamStruct (invPow J) (Λ J) (fn289 b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, field167, small, log_pow_le_pow b one_pos, eventually_ge_atTop 2]
      with J eq32 ht small range tendstoAtTop
    obtain ⟨hη, h6⟩ := zero_invPow_and_invPow_one ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := div_le_and_upperEnd h0 h1 hη h6 hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := eq32 (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (upperEnd_le h0 hη h6 hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' field38 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      addFintype2 (hKN P h.1 h.2).2 hη.le (field_nonempty h0 h1 hη h6 hL small)
        (window_subset_iooDiv h0 h1 hη h6 low (high.trans h.1)) (field_card_mul_logRatio h0 h1 hη h6) (lam := fn289 b J)
        fun l hl => (mem l hl).2.trans pow_le5
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then eq21 (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (field_card_le_div h0 h1 hη h6).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [invPow, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (field38 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := leMemField.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_eq_gt_div3 (by omega) 2 (field167.mono fun J ht => ?_), ?_⟩
  · exact aux362 h0 h1 (zero_invPow_and_invPow_one ht).1 (zero_invPow_and_invPow_one ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_eq_gt_div3 (b := b) (by omega) 1 (f := fun J => sumMemInvPowMulLogRatio J (Λ J))
      (field167.mono fun J ht => by
        simpa only [pow_one] using abs_sum_mem_field h0 h1 (zero_invPow_and_invPow_one ht).1 (zero_invPow_and_invPow_one ht).2 (by positivity))

end CoreLib.JetTheory.NSAddFintypeLam
