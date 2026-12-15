import Arithmetic.ExplicitBounds.SubspaceTheorem.ImpFieldNumberImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumInfiniteEqInfEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber17
import Arithmetic.ExplicitBounds.SubspaceTheorem.SubLogDiv
import Arithmetic.ExplicitBounds.SubspaceTheorem.CarrierEqEqGtSmul
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem sumInfinite_eq_sub_log {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) :
    sumInfinitePlaceSum L T f3 f4 x = -Real.log (lhs L T f3 f4 x) / (Module.finrank ℚ K : ℝ) := by
  rw [log_lhs_eq_sum L T f3 f4 hx hI hT]
  unfold sumInfinitePlaceSum
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (f3 w i)
      ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (f3 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (zero_lt_infiniteNorm2_3 w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm2 v x / v (L (f4 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) := by
    intro v fn94
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (zero_lt_finiteNorm2_2 v hx).ne' (FinitePlace.pos_iff.mpr (hT v fn94 i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem exists_ne_zero_and_eq_zero_or (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (f5 : ℕ → ℕ) (hMin : FieldNumberFieldFin3) (hMk : FieldNumberFieldFinrank21 C₃) (f6 : FieldNumberFieldFinrank13 C₇)
    (hSP : FieldNumberFieldFinrank11 f5) (h6 : LeImpField14 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : IsIntegralAndLe (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight2 L)))
    (h8 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight2 L)) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R)
    (hF : Frames2 L T f3 f4) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (kappa38 G C₃ C₇ Cₛ f5 n R d t : ℝ) * oneAddListHeight2_2 L < affineHeight2 x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), NeBotAnd L U ∧ x ∈ U) ∨
      sumInfinitePlaceSum L T f3 f4 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight2 x +
        (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, h9, x4, -, -, -, x2, x5⟩ := fieldNumber30
  by_cases hD0 : (∃ w i, L (f3 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (f4 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, fn94, i, h0⟩
    · exact ⟨f3 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨f4 v i, (hF.2 v fn94).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have h10 : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (f3 w₀ ⟨0, h10⟩)
  have h11 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, h14, x3, -⟩ := x2 K n R L T
  obtain ⟨x6, h15⟩ := x4 K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h11
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h10
  have h16 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = oneAddListHeight2_2 L := ⟨_, rfl⟩
  have h17 : H = 1 + listHeight2 L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have h18 : 1 ≤ H := by
    rw [h17]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight2 L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have h19 : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have i1 : IsIntegralAndLe L' h₁ := by
    intro r j
    rw [h19, hh₁]
    exact hInt r j
  have h20 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h22 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [h17]; linarith) (Nat.cast_nonneg _)
  have h24 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact h8 r
  have h25 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h26 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (h25 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames2 L' T f3 f4 := ⟨fun w => h26 _ (hF.1 w), fun v fn94 => h26 _ (hF.2 v fn94)⟩
  obtain ⟨μ, hμ, h27, h28, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (f5 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h29 : c ≤ (f5 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [h17]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at h28
  rw [← hx', ← hc] at hμf
  have h30 : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have h33 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact h27 j
  have h34 : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (f3 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [h34]
    exact mul_ne_zero (mul_ne_zero (h25 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (f4 v i) ⬝ᵥ x' ≠ 0 := fun v fn94 i => by
    rw [h34]
    exact mul_ne_zero (mul_ne_zero (h25 _) hμ) (hT v fn94 i)
  have h35 : ∀ w i, L (f3 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x' ≠ 0 := fun v fn94 i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v fn94 i)
  have hgx' : affineHeight2 x' = affineHeight2 x := by
    rw [hx']
    exact hHs K n x μ hμ
  have h36 : lhs L T f3 f4 x' = lhs L T f3 f4 x := by
    rw [hx']
    exact h9 K n R L T f3 f4 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => subLogDiv v (L' (f4 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (f3 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have h37 : x' ∈ fn226 (ImpImp4.eqInfEq L' T f3 f4) a := by
    rw [ha]
    exact mem_eqInf_eq_gt L' T f3 f4 (fun r j => (i1 r j).1) h33 hT'
  have h38 : iSupInfinitePlaceISup (ImpImp4.eqInfEq L' T f3 f4) b x' = 1 := by
    rw [hb]
    exact iSup_eqInf_infinitePlace_eq L' T f3 f4 h10 hI'
  have h39 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have h40 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affineHeight2 x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := le_mul14 w (fun j => (i1 r j).2) x'
      have h2 := h28 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm2 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight2 x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, h41⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have h42 : 0 ≤ S₀ := by
    rw [h41]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight2 x + S₀ := by
    rw [hB, h41]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) h16
    linarith
  have h43 : ∀ w i, b w i ≤ affineHeight2 x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have h44 : -sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L' T f3 f4) a b ≤ d * (R * affineHeight2 x + S₀) := by
    have h1 := sub_sumInfinite_eqInf_eq L' T f3 f4 hF' (fun r j => (i1 r j).1) h33 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight2 x + S₀) := by
          rw [hB, h41]
          ring
  obtain ⟨xs, lam, h45⟩ := hMin n R K L' T f3 f4 hF' a b
  obtain ⟨x7, hlm⟩ := x5 K n R L' T f3 f4 hF' a b xs lam h45
  have hli : LinearIndependent K xs := h45.1
  have htop : fn236 xs n = ⊤ := eq_top5 hli
  obtain ⟨x8, h46, h47⟩ : ∃ x8, x' ∈ fn236 xs x8 ∧ ∀ k < x8, x' ∉ fn236 xs k := by
    classical
    have hex : ∃ k, x' ∈ fn236 xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have h48 : 1 ≤ x8 := by
    rcases Nat.eq_zero_or_pos x8 with h0 | h0
    · rw [h0, zero_eq_bot2, Submodule.mem_bot] at h46
      exact absurd h46 h30
    · exact h0
  have h49 : x8 ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact h47 n hcon (by rw [htop]; exact Submodule.mem_top)
  have h50 : lam ⟨x8 - 1, by omega⟩ ≤ 1 := by
    have h1 := (h45.2 ⟨x8 - 1, by omega⟩).2.2 x' h37 (h47 (x8 - 1) (by omega))
    rwa [h38] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + f5 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have h51 : (kappa38 G C₃ C₇ Cₛ f5 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38
    push_cast
    ring
  obtain ⟨x9, x10, h52, h53, h54⟩ := zero_le_and_add (C₃ n R d) (C₇ n R d) (Cₛ n R d) (f5 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at h52 h53 h54
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have h55 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have h56 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have h57 : (0 : ℝ) ≤ H := by linarith
  have h58 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (kappa38 G C₃ C₇ Cₛ f5 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [h51]; linarith) h57
  have hsS : oneAddLogAbsDiscr K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : oneAddLogAbsDiscr K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have oneLeField2 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h17]
      linarith
    rw [e]
    linarith
  have h59 : oneAddLogAbsDiscr K h₁ + S₀ ≤ M * H := by
    have e : oneAddLogAbsDiscr K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have oneLe7 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + f5 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) h18
      linarith
    have addLePow : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + f5 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right x10 h57
    have oneLeField2 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h17]
      linarith
    have mulFieldLeField : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + f5 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + f5 d * H) := by
      ring
    rw [e, h41]
    linarith
  have x11 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (oneAddLogAbsDiscr K h₁ + S₀) ≤ affineHeight2 x := by
    rw [← hg]
    have oneLe7 : g * (oneAddLogAbsDiscr K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left h59 hg0
    have addLePow := h58 (g * M) h52
    have oneLeField2 : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos h10 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos h10 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h60 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have h61 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h62 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have h63 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, x8 ≤ k ∧
      Real.log (prodMemAbsNorm T) / d + affineHeight2 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, x12, h64⟩ := hE
    have h65 : 1 ≤ k := le_trans h48 x12
    have hω := h6 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ i1 h20 T f3 f4 hF' a b xs lam h45 (affineHeight2 x) S₀ h42 h43 h44 k hk h65 h64
      x11
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight2 x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight2 (fn44 (castLEAbbrevEq xs k hk.le)) ≤
        affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω h55
    have h66 : (C₇ n R d : ℝ) * oneAddLogAbsDiscr K h₁ < affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have oneLe7 : (C₇ n R d : ℝ) * oneAddLogAbsDiscr K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have addLePow := mul_le_mul_of_nonneg_right oneLe7
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have mulFieldLeField := h58 _ h53
      linarith
    rw [hs₁] at h64
    have hN1 : 0 ≤ Real.log (prodMemAbsNorm T) / d := div_nonneg h14 (by linarith)
    have h67 := f6 n R d K hd L' h₁ i1 h20 T f3 f4 hF' a b xs lam h45 k hk h65
      (by linarith)
    refine ⟨fn236 xs k, neBot2 L hli hk h65 ?_, ?_⟩
    · have e := carrierEq_eq_gt_smul L h25 (fn44 (castLEAbbrevEq xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact h67
    · have h1 : x' ∈ fn236 xs k := le173 xs x12 h46
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (prodMemAbsNorm T) / d := ⟨_, rfl⟩
    have h68 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have h69 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg h15 hq.le
    have h70 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg h14 (by linarith)
    have h71 : ∀ k (hk : k < n), x8 ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk x12
      have := hE k hk x12
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := sum_fin_log_le lam x7 hlm h48 h49 (fun _ => h50)
      (add_nonneg h70 h69) h71
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight2 x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have h72 : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have h73 : (d : ℝ) * ν = Real.log (prodMemAbsNorm T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have x13 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (prodMemAbsNorm T) + d * (ε' / 2) := by
      have oneLe7 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have addLePow := mul_le_mul_of_nonneg_left h72 (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [h73] at e
      linarith
    have h74 := hMk n R d K hd L' h₁ i1 h20 T f3 f4 hF' a b xs lam h45
    rw [Real.log_prod (fun j _ => (x7 j).ne')] at h74
    have x14 := (abs_le.mp h74).1
    have hV := sumInfinite_eqInf_eq_gt L L' m h19 (fun r j => (i1 r j).1) T f3 f4 h30 h33 hm
      h24 h35 hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm2 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (zero_lt_infiniteNorm2_3 w h30) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm2 v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') ≤ d * affineHeight2 x + c := by
      have h1 : Real.log (relativeLogHeight2 x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') := by
        unfold relativeLogHeight2
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (zero_lt_infiniteNorm2_3 w h30) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight2 x') = d * affineHeight2 x := by
        have e : affineHeight2 x' = Real.log (relativeLogHeight2 x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have x15 := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h75 : (C₃ n R d : ℝ) * oneAddLogAbsDiscr K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have oneLe7 := mul_le_mul_of_nonneg_left hsS h3
      have addLePow : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have h76 : (n : ℝ) * c ≤ d * ((n : ℝ) * f5 d * H) := by
      have oneLe7 := mul_le_mul_of_nonneg_left h29 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have addLePow : (n : ℝ) * f5 d * H ≤ d * ((n : ℝ) * f5 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have h77 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have oneLe7 := mul_le_mul_of_nonneg_left h22 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, eqGt5⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (f5 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have h78 : 2 * ((t : ℝ) + 1) * Z * H ≤ affineHeight2 x := by
      have := h58 _ h54
      rw [eqGt5]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have x16 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have x17 : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * f5 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [eqGt5]
      linarith
    have h79 : -Real.log (lhs L T f3 f4 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight2 x) + (n.choose 2 : ℝ) * Real.log (prodMemAbsNorm T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight2 x) = n * (d * affineHeight2 x) + d * ε' := by
        rw [hε']
        ring
      rw [← h36, e]
      linarith
    rw [sumInfinite_eq_sub_log L T f3 f4 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / d) * d = (n.choose 2 : ℝ) * Real.log (prodMemAbsNorm
        T) := by
      rw [mul_assoc, div_mul_cancel₀ _ h68]
    rw [add_mul, e]
    linarith

theorem impField11 : ImpFieldNumberImp5 := by
  intro G C₃ C₇ Cₛ f5 hMin hMk f6 x4 x5 hSc hSP h6 n R d t hn K _ _ hd L x hx hno hA T f3 f4
    hF
  obtain ⟨-, -, -, -, -, x6, x2, -⟩ := fieldNumber30
  obtain ⟨-, -, x3, -⟩ := x2 K n R L T
  obtain ⟨m, hm, hInt, h8⟩ := hSc n R d K hd L
  have hB : ((powMulAddOneDef n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold powMulAddOneDef
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases exists_ne_zero_and_eq_zero_or G C₃ C₇ Cₛ f5 hMin hMk f6 hSP h6 hn hd L m hm hInt h8 T f3
    f4 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := x6 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight2 L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := x5 n K U hU.2.1
    have x7 := x4 n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight2 L + n ≤ ((n : ℝ) + 1) * (1 + listHeight2 L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end ExplicitBounds2.SubspaceTheorem2
