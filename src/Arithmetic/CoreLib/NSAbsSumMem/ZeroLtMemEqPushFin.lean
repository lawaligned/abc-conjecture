module

public import Arithmetic.CoreLib.NSAbsSumMem.LoadStructMul
public import Arithmetic.CoreLib.NSAbsSumMem.MemEqNormNumTheorem
import Arithmetic.CoreLib.NSAbsSumMem.MulPowLeExpOfExistsZero

@[expose] public section

open Finset

namespace CoreLib.NSAbsSumMem.NSFinImpZero
open finAddFinFinOption

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → Plane} {hm : LabelledNetwork κ → Λ}
  {L : Fin 3 → (NS3 → Fin (2 ^ u)) → ℚ} {H : ℝ}

def FinImpZeroLeImp (u J : ℕ) (L : Fin 3 → (NS3 → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (NS3 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      fn105 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ ExistsZeroLtAndLe (H ^ k) (R P) (falseEqTrue2 zeroFalseTheoremStruct fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem zero_eq_sum2 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (l2 : LoadStructMul pos hm h)
    (hu : 300 ≤ u) (h6 : 0 < J) (tendstoAtTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : FinImpZeroLeImp u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → structImpFinImpFin (κ * h) k}
    (hτ : τ ∈ aux25 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (Struct63 (κ * h) → Fin (u * k + 1)) → (LabelledNetwork (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, fn246 L (τ 0) = ∑ P, R P ∧
      ∀ P, ExistsZeroLtAndLe ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ oneDivNatDef) (R P)) (powerOf n (powerOf β (univFinsetOffDiag pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : Struct63 (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => eqEq12 fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [fn246, hsum, eqEq_eq_gt_of_eqEq_eq]
  · refine ExistsZeroLtAndLe.aux301 (existsZero_pow_mul_pow hpos l2 _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (existsImp_powerOf_mul_powerOf _ n β).1
    have x2 := le_mul_mul_add hu h6 tendstoAtTop hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := sqrt_div_mul_add (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using x2)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have h8 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_eqEq_abs_le_prod_sum_abs _ x
      _ ≤ ∏ _s : Struct63 (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem existsFintype_one_div_pow [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (l2 : LoadStructMul pos hm h)
    (hu : 300 ≤ u) (h6 : 0 < J) (tendstoAtTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : FinImpZeroLeImp u J L H) {e b : ℝ}
    (hL : Struct42 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    ExistsFintypeImpCardLe θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (powerOf n (push hm (fn107 κ (Fin (2 ^ u))))) (powerOf n (powerOf β (univFinsetOffDiag pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, eqGt5⟩ := aux294 L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := powerOf_eq_powerOf_mul_of_exists (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : aux25 (κ * h) k 1 A A => zero_eq_sum2 hpos hh l2 hu h6 tendstoAtTop hH hβ hk hE τ.2
  let x : (Λ → Fin n → LabelledNetwork κ → Fin (2 ^ u)) → LabelledNetwork (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (oneDivNatDef e)) i (oneDivNatDef e)
  refine ⟨aux25 (κ * h) k 1 A A × (Struct63 (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (aux25 (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine ExistsImpEqGtDef.aux229 ?_ (hR t.1 t.2).1
    exact ExistsImpEqGtDef.sub' (fun _ w e => r e (fun i => w i (oneDivNatDef e)) 0) fun _ => rfl
  · have h1 : powerOf n (push hm (fn107 κ (Fin (2 ^ u)))) z = powerOf 1 (fn107 (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ aux25 (κ * h) k 1 A A,
        (aux3 (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => fn246 L (τ i)) (x z) : ℝ) =
        ∑ t : aux25 (κ * h) k 1 A A × (Struct63 (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [aux3, hsum τ]
    have h3 := eqGt5 (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem zeroLt_memEq_push_fin [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (l2 : ∀ h, 0 < h → LoadStructMul pos hm h) (hu : 300 ≤ u) (h6 : 0 < J) (tendstoAtTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (h8 : 1 ≤ H) (hH : FinImpZeroLeImp u J L H) (hL : Struct42 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    ZeroLtImpExistsMem memEqNorm_numTheorem (push hm (fn107 κ (Fin (2 ^ u)))) (powerOf β (univFinsetOffDiag pos u)) := by
  refine ZeroLtImpExistsMem.aux423 (integral_len.powerOf β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg h8
  obtain ⟨n₁, hn₁⟩ := mul_pow_mul_log (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := mul_pow_le_exp_of_exists_zero (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, x2, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have h9 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans h9)).trans hn
  have h10 : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, x3, x4⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have h11 : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, x5⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have h14 : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have h15 : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have h16 : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (existsFintype_one_div_pow hpos hh (l2 h hh) hu h6 tendstoAtTop hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine one_div_pow_div (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (mul_le6 (by omega) (by omega) h14).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le h8), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end CoreLib.NSAbsSumMem.NSFinImpZero
