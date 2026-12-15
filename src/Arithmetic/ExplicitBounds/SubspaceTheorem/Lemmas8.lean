import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberFieldFin
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber17
import Arithmetic.ExplicitBounds.SubspaceTheorem.SubLogDiv
import Arithmetic.ExplicitBounds.SubspaceTheorem.CarrierEqEqGtSmul
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}


set_option maxHeartbeats 600000 in
theorem impField10 : ImpFieldNumberImp4 := by
  intro G C₃ C₇ Cₛ x2 hMin hMk x3 hSc hSP x4 n R d t hn K _ _ hd L T h6 h8 hF x hx hlhs hA
  obtain ⟨hHs, h15, x9, -, -, -, x5, x10⟩ := fieldNumber30
  by_cases hD0 : (∃ w i, L (h6 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (h8 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, fn94, i, h0⟩
    · exact ⟨h6 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨h8 v i, (hF.2 v fn94).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have h16 : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (h6 w₀ ⟨0, h16⟩)
  have h17 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, x6, x7, x8⟩ := x5 K n R L T
  obtain ⟨h18, h19⟩ := x9 K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h17
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h16
  have h20 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : oneAddListHeight2AddLog L T = 1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (prodMemAbsNorm T) := rfl
  obtain ⟨m, hm, hInt, h22⟩ := hSc n R d K hd L
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight2 L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have h24 : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have i1 : IsIntegralAndLe L' h₁ := by
    intro r j
    rw [h24, hh₁]
    exact hInt r j
  have h25 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h26 : h₁ ≤ (Cₛ n R d : ℝ) * oneAddListHeight2AddLog L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  have h27 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact h22 r
  have h9 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h28 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (h9 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames2 L' T h6 h8 := ⟨fun w => h28 _ (hF.1 w), fun v fn94 => h28 _ (hF.2 v fn94)⟩
  obtain ⟨μ, hμ, h29, h30, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (x2 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h33 : c ≤ (x2 d : ℝ) * oneAddListHeight2AddLog L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at h30
  rw [← hx', ← hc] at hμf
  have h34 : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have h35 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact h29 j
  have h36 : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (h6 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [h36]
    exact mul_ne_zero (mul_ne_zero (h9 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (h8 v i) ⬝ᵥ x' ≠ 0 := fun v fn94 i => by
    rw [h36]
    exact mul_ne_zero (mul_ne_zero (h9 _) hμ) (hT v fn94 i)
  have h37 : ∀ w i, L (h6 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (h8 v i) ⬝ᵥ x' ≠ 0 := fun v fn94 i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v fn94 i)
  have hgx' : affineHeight2 x' = affineHeight2 x := by
    rw [hx']
    exact hHs K n x μ hμ
  have h38 : lhs L T h6 h8 x' = lhs L T h6 h8 x := by
    rw [hx']
    exact h15 K n R L T h6 h8 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => subLogDiv v (L' (h8 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (h6 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have h39 : x' ∈ fn226 (ImpImp4.eqInfEq L' T h6 h8) a := by
    rw [ha]
    exact mem_eqInf_eq_gt L' T h6 h8 (fun r j => (i1 r j).1) h35 hT'
  have h40 : iSupInfinitePlaceISup (ImpImp4.eqInfEq L' T h6 h8) b x' = 1 := by
    rw [hb]
    exact iSup_eqInf_infinitePlace_eq L' T h6 h8 h16 hI'
  have h41 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have h42 : Real.log n ≤ n := by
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
      have h2 := h30 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm2 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight2 x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, h43⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have h44 : 0 ≤ S₀ := by
    rw [h43]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight2 x + S₀ := by
    rw [hB, h43]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) h20
    linarith
  have h45 : ∀ w i, b w i ≤ affineHeight2 x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have h46 : -sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L' T h6 h8) a b ≤ d * (R * affineHeight2 x + S₀) := by
    have h1 := sub_sumInfinite_eqInf_eq L' T h6 h8 hF' (fun r j => (i1 r j).1) h35 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight2 x + S₀) := by
          rw [hB, h43]
          ring
  obtain ⟨xs, lam, h47⟩ := hMin n R K L' T h6 h8 hF' a b
  obtain ⟨x11, hlm⟩ := x10 K n R L' T h6 h8 hF' a b xs lam h47
  have hli : LinearIndependent K xs := h47.1
  have htop : fn236 xs n = ⊤ := eq_top5 hli
  obtain ⟨x12, h48, h49⟩ : ∃ x12, x' ∈ fn236 xs x12 ∧ ∀ k < x12, x' ∉ fn236 xs k := by
    classical
    have hex : ∃ k, x' ∈ fn236 xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have h50 : 1 ≤ x12 := by
    rcases Nat.eq_zero_or_pos x12 with h0 | h0
    · rw [h0, zero_eq_bot2, Submodule.mem_bot] at h48
      exact absurd h48 h34
    · exact h0
  have h51 : x12 ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact h49 n hcon (by rw [htop]; exact Submodule.mem_top)
  have h52 : lam ⟨x12 - 1, by omega⟩ ≤ 1 := by
    have h1 := (h47.2 ⟨x12 - 1, by omega⟩).2.2 x' h39 (h49 (x12 - 1) (by omega))
    rwa [h40] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + x2 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have h10 : (kappa38 G C₃ C₇ Cₛ x2 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38
    push_cast
    ring
  obtain ⟨x13, x14, h53, h54, h55⟩ := zero_le_and_add (C₃ n R d) (C₇ n R d) (Cₛ n R d) (x2 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at h53 h54 h55
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have h56 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have h57 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have h11 : (0 : ℝ) ≤ oneAddListHeight2AddLog L T := by linarith
  have h58 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * oneAddListHeight2AddLog L T ≤ (kappa38 G C₃ C₇ Cₛ x2 n R d t : ℝ) * oneAddListHeight2AddLog L T := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [h10]; linarith) h11
  have hsS : oneAddLogAbsDiscr K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * oneAddListHeight2AddLog L T := by
    have e : oneAddLogAbsDiscr K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have h59 : oneAddLogAbsDiscr K h₁ + Real.log (prodMemAbsNorm T) + S₀ ≤ M * oneAddListHeight2AddLog L T := by
    have e : oneAddLogAbsDiscr K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have oneLe7 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * oneAddListHeight2AddLog L T + Cₛ n R d * oneAddListHeight2AddLog L T + x2 d * oneAddListHeight2AddLog L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * oneAddListHeight2AddLog L T := le_mul_of_one_le_right (by linarith) x8
      linarith
    have addLePow : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + x2 d)) * oneAddListHeight2AddLog L T ≤ M * oneAddListHeight2AddLog L T :=
      mul_le_mul_of_nonneg_right x14 h11
    have oneLeField2 : 1 + Real.log |(discr K : ℝ)| + Real.log (prodMemAbsNorm T) ≤ oneAddListHeight2AddLog L T := by
      rw [hhh']
      linarith
    have mulFieldLeField : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + x2 d)) * oneAddListHeight2AddLog L T =
        oneAddListHeight2AddLog L T + Cₛ n R d * oneAddListHeight2AddLog L T + R * (n * oneAddListHeight2AddLog L T + Cₛ n R d * oneAddListHeight2AddLog L T + x2 d * oneAddListHeight2AddLog L T) := by
      ring
    rw [e, h43]
    linarith
  have x15 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (oneAddLogAbsDiscr K h₁ + Real.log (prodMemAbsNorm T) + S₀) ≤ affineHeight2 x := by
    rw [← hg]
    have oneLe7 : g * (oneAddLogAbsDiscr K h₁ + Real.log (prodMemAbsNorm T) + S₀) ≤ g * (M * oneAddListHeight2AddLog L T) :=
      mul_le_mul_of_nonneg_left h59 hg0
    have addLePow := h58 (g * M) h53
    have oneLeField2 : g * (M * oneAddListHeight2AddLog L T) = g * M * oneAddListHeight2AddLog L T := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos h16 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos h16 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h60 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have h61 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h62 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have h63 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, x12 ≤ k ∧
      affineHeight2 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    obtain ⟨k, hk, x16, h64⟩ := hE
    have h65 : 1 ≤ k := le_trans h50 x16
    have hω := x4 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ i1 h25 T h6 h8 hF' a b xs lam h47 (affineHeight2 x) S₀ h44 h45 h46 k hk h65 h64
      x15
    rw [hu₁] at hω
    rw [hs₁] at h64
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight2 x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight2 (fn44 (castLEAbbrevEq xs k hk.le)) ≤
        affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω h56
    have h14 : (C₇ n R d : ℝ) * oneAddLogAbsDiscr K h₁ < affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have oneLe7 : (C₇ n R d : ℝ) * oneAddLogAbsDiscr K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * oneAddListHeight2AddLog L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have addLePow := mul_le_mul_of_nonneg_right oneLe7
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have mulFieldLeField := h58 _ h54
      linarith
    have h66 := x3 n R d K hd L' h₁ i1 h25 T h6 h8 hF' a b xs lam h47 k hk h65
      (by linarith)
    refine ⟨fn236 xs k, neBot2 L hli hk h65 ?_, ?_⟩
    · have e := carrierEq_eq_gt_smul L h9 (fn44 (castLEAbbrevEq xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact h66
    · have h1 : x' ∈ fn236 xs k := le173 xs x16 h48
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    exfalso
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight2 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have h67 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg h19 hq.le
    have h68 : ∀ k (hk : k < n), x12 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk x16
      have := hE k hk x16
      rwa [hs₁, ← hq'] at this
    have hsum := sum_fin_log_le lam x11 hlm h50 h51 (fun _ => h52) h67 h68
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight2 x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have h69 : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have h70 := hMk n R d K hd L' h₁ i1 h25 T h6 h8 hF' a b xs lam h47
    rw [Real.log_prod (fun j _ => (x11 j).ne')] at h70
    have x17 := (abs_le.mp h70).1
    have x18 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans h69) (by linarith)
    have hV := sumInfinite_eqInf_eq_gt_subLog_infinitePlace_eq L L' m h24 T h6 h8 h34 h35 hm h27 h37 hT''
    rw [← ha, ← hb, hd] at hV
    have h71 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (relativeLogHeight2 x) = d * affineHeight2 x := by
      have e : affineHeight2 x = Real.log (relativeLogHeight2 x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have h72 : 0 < lhs L T h6 h8 x' := zero_lt_lhs L T h6 h8 h34 h37 hT''
    have h73 : Real.log (lhs L T h6 h8 x') ≤ -(n * (d * affineHeight2 x)) - d * ε' := by
      have h1 := Real.log_le_log h72 (h38.symm ▸ hlhs)
      rw [Real.log_rpow h18, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * affineHeight2 x) =
          -(n * (d * affineHeight2 x)) - d * ε' := by
        rw [hε']
        ring
      linarith
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm2 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (zero_lt_infiniteNorm2_3 w h34) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm2 v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') ≤ d * affineHeight2 x + c := by
      have h1 : Real.log (relativeLogHeight2 x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') := by
        unfold relativeLogHeight2
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (zero_lt_infiniteNorm2_3 w h34) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight2 x') = d * affineHeight2 x := by
        have e : affineHeight2 x' = Real.log (relativeLogHeight2 x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have x19 := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h74 : (C₃ n R d : ℝ) * oneAddLogAbsDiscr K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * oneAddListHeight2AddLog L T) := by
      have oneLe7 := mul_le_mul_of_nonneg_left hsS h3
      have addLePow : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * oneAddListHeight2AddLog L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * oneAddListHeight2AddLog L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have h75 : (n : ℝ) * c ≤ d * ((n : ℝ) * x2 d * oneAddListHeight2AddLog L T) := by
      have oneLe7 := mul_le_mul_of_nonneg_left h33 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have addLePow : (n : ℝ) * x2 d * oneAddListHeight2AddLog L T ≤ d * ((n : ℝ) * x2 d * oneAddListHeight2AddLog L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have h76 : (n : ℝ) * Real.log (prodMemAbsNorm T) ≤ d * ((n : ℝ) * oneAddListHeight2AddLog L T) := by
      have h1 : Real.log (prodMemAbsNorm T) ≤ oneAddListHeight2AddLog L T := by
        rw [hhh']
        linarith
      have oneLe7 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have addLePow : (n : ℝ) * oneAddListHeight2AddLog L T ≤ d * ((n : ℝ) * oneAddListHeight2AddLog L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have h77 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * oneAddListHeight2AddLog L T) := by
      have oneLe7 := mul_le_mul_of_nonneg_left h26 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have eqGt5 : (d : ℝ) * (ε' / 2) ≤ d * (oneAddListHeight2AddLog L T * ((n : ℝ) * (x2 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * oneAddListHeight2AddLog L T) +
          d * ((n : ℝ) * x2 d * oneAddListHeight2AddLog L T) + d * ((n : ℝ) * oneAddListHeight2AddLog L T) +
          d * ((n : ℝ) * Cₛ n R d * oneAddListHeight2AddLog L T) = d * (oneAddListHeight2AddLog L T * ((n : ℝ) * (x2 d + Cₛ n R d + 1) +
            (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * affineHeight2 x + c) = n * (d * affineHeight2 x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left eqGt5 (by linarith : (0 : ℝ) < d)
    have hH : affineHeight2 x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (x2 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * oneAddListHeight2AddLog L T := by
      have e : affineHeight2 x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := h58 _ h55
    linarith

theorem impField9 : ImpFieldNumberImp3 := by
  intro G C₃ C₇ Cₛ x2 hMin hMk x3 x9 x10 hSc hSP x4 n R d t hn K _ _ hd L T h6 h8 hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, x11, x5, -⟩ := fieldNumber30
  obtain ⟨hD, x6, x7, x8⟩ := x5 K n R L T
  have hhh' : oneAddListHeight2AddLog L T = 1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (prodMemAbsNorm T) := rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h10 : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (kappa38 G C₃ C₇ Cₛ x2 n R d t : ℝ) := by
    unfold kappa38
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + x2 d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have h11 : (0 : ℝ) ≤ oneAddListHeight2AddLog L T := by linarith
  rcases impField10 G C₃ C₇ Cₛ x2 hMin hMk x3 hSc hSP x4 n R d t hn K hd L T h6 h8 hF x
    hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := x11 K n R L r hr0
    have e1 : oneAddListHeight2AddLog L T ≤ (kappa38 G C₃ C₇ Cₛ x2 n R d t : ℝ) * oneAddListHeight2AddLog L T := by
      have : (1 : ℝ) ≤ kappa38 G C₃ C₇ Cₛ x2 n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left h11 this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have h9 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : NeBotAnd (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [carrierEq_eq_gt_smul L h9]; exact hU.2.2⟩
    have h15 : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + listHeight2 L) := mul_nonneg hs (by linarith)
    have x12 := x9 n R K (fun r => (m r : K) • L r) _ hInt h15 U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := x10 n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + listHeight2 L) ≤ Cₛ n R d * oneAddListHeight2AddLog L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * oneAddListHeight2AddLog L T := le_mul_of_one_le_right (by linarith) x8
    have h14 : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + listHeight2 L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * oneAddListHeight2AddLog L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have oneLe7 := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + listHeight2 L) + n ≤ (Cₛ n R d + n) * oneAddListHeight2AddLog L T) this
      linarith
    have x13 := mul_le_mul_of_nonneg_right (hK.trans h10) h11
    linarith

end ExplicitBounds2.SubspaceTheorem2
