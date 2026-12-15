import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSElimEqGt.SumMemLeSumMemLogAdd

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module _root_.AbcStatement2
  Height Arithmetic2.V.EffectiveForm
open CoreLib.ModP (Fbar)
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open Fintype (card)

theorem bounded2_4 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem natDegree6 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : NatDegreeLeAndBounded2Coeff g P) (hg : g ≤ g') : NatDegreeLeAndBounded2Coeff g' P :=
  ⟨h.1.trans hg, fun j => bounded2_4 (h.2 j) hg⟩

theorem boundedAnd {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ} (h :
    NSAddCardAdd.Bounded2AndNatDegree g 𝒜)
    (hg : g ≤ g') : NSAddCardAdd.Bounded2AndNatDegree g' 𝒜 :=
  ⟨bounded2_4 h.1 hg, natDegree6 h.2.1 hg, fun f i => natDegree6 (h.2.2.1 f i) hg,
    fun f => natDegree6 (h.2.2.2 f) hg⟩

section Sec40
variable {M x y i j : ℕ}
private theorem pow_add_pow_le3 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mul_le_pow_add3 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end Sec40

section Zero4
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem le89 (hG : MonotoneAndAddPow a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h6 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h6)
    _ ≤ G b := hG.2 b

private theorem le_pow_add_one5 (hG : MonotoneAndAddPow a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le89 hG hE hx

private theorem monotone_eq_gt_pow (hG : MonotoneAndAddPow a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_pow_add_one5 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem le_pow_add_one3 (hG : MonotoneAndAddPow a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le138 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_add_pow_add_pow_one {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end Zero4

theorem mul_add_mul_one_add_mul_add {a : ℕ} {G G' : ℕ → ℕ} (hS : Pred28 a G G')
    {s n k d arg23 field77 h6 Hc g1 bool x2 km x3 : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h8 : arg23 ≤ s)
    (hsa : field77 = s + a) (h9 : h6 = s + n * k)
    (h10 : Hc = NS393.NSElimEqGt.NSZeroLtImp.addOneMulOneAdd G field77) (hg1 : g1 = Hc + field77 + n * k)
    (h11 : bool ≤ G g1) (h14 : x2 = G h6 + field77)
    (h15 : km = G x2 + bool + 2 * d * field77 * field77 + d * field77 + 2 * field77 + k + 1)
    (hg3 : x3 = km + G h6 + 8 * (field77 * field77) + 8 * field77 + 8) :
    G x3 + (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * s) ≤ G' s := by
  have hG : MonotoneAndAddPow a G := hS.1
  have mono := monotone_eq_gt_pow (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have h16 : k ≤ G^[0] s := hk
  have h17 : field77 ≤ G^[1] s := by
    rw [hsa]
    exact le_pow_add_one5 hG 0 (by norm_num)
      (pow_add_pow_le3 (by omega) (le138 hs0) (le_add_pow_add_pow_one le_rfl))
  have h18 : h6 ≤ G^[1] s := by
    rw [h9]
    exact le_pow_add_one5 hG 0 (by norm_num) (pow_add_pow_le3 (by omega) (le138 hs0)
      (mul_le_pow_add3 (le_add_pow_add_pow_one hn) (le138 h16)))
  have h19 : G h6 ≤ G^[2] s := le_pow_add_one3 hG h18
  have h20 : G field77 ≤ G^[2] s := le_pow_add_one3 hG h17
  have h22 : field77 ≤ G^[2] s := h17.trans (mono (by norm_num))
  have h24 : k ≤ G^[2] s := h16.trans (mono (by norm_num))
  have h25 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := le138 (a := a) h22
  have x4 := le138 (a := a) h20
  have x5 := pow_add_pow_le3 h25 (pow_add_pow_le3 h25 p1 pS) (mul_le_pow_add3 pS pS)
  have x6 := mul_le_pow_add3 x4 x5
  have oneLemmaFintype := pow_add_pow_le3 h25 (pow_add_pow_le3 h25 p1 x6) (mul_le_pow_add3 pS pS)
  have x7 := pow_add_pow_le3 h25 (mul_le_pow_add3 (pow_add_pow_le3 h25 pS p1) oneLemmaFintype) x6
  have h26 : Hc = (field77 + 1) * (1 + G field77 * (1 + field77 + field77 * field77) + field77 * field77) +
      G field77 * (1 + field77 + field77 * field77) := by rw [h10]; rfl
  have h27 : g1 ≤ G^[3] s := by
    rw [hg1, h26]
    exact le_pow_add_one5 hG 2 (by norm_num) (pow_add_pow_le3 h25 (pow_add_pow_le3 h25 x7 pS)
      (mul_le_pow_add3 (le_add_pow_add_pow_one hn) (le138 h24)))
  have h28 : x2 ≤ G^[3] s := by
    rw [h14]
    exact le_pow_add_one5 hG 2 (by norm_num) (pow_add_pow_le3 h25 (le138 h19) pS)
  have h29 : bool ≤ G^[4] s := h11.trans (le_pow_add_one3 hG h27)
  have h30 : G x2 ≤ G^[4] s := le_pow_add_one3 hG h28
  have h33 : field77 ≤ G^[4] s := h17.trans (mono (by norm_num))
  have h34 : k ≤ G^[4] s := h16.trans (mono (by norm_num))
  have h35 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h36 : arg23 ≤ G^[4] s := h8.trans (hs0.trans (mono (by norm_num)))
  have h37 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have oneVarsVariable := le_add_pow_add_pow_one (G := G) (s := s) (i := 4) hd
  have eqCompToLinearMap := le138 (a := a) h33
  have h38 : km ≤ G^[5] s := by
    rw [h15]
    have t1 := pow_add_pow_le3 h37 (le138 h30) (le138 h29)
    have t2 := pow_add_pow_le3 h37 t1 (mul_le_pow_add3 (mul_le_pow_add3 (mul_le_pow_add3 r2 oneVarsVariable) eqCompToLinearMap) eqCompToLinearMap)
    have x8 := pow_add_pow_le3 h37 (pow_add_pow_le3 h37 t2 (mul_le_pow_add3 oneVarsVariable eqCompToLinearMap)) (mul_le_pow_add3 r2 eqCompToLinearMap)
    exact le_pow_add_one5 hG 4 (by norm_num) (pow_add_pow_le3 h37 (pow_add_pow_le3 h37 x8 (le138 h34)) r1)
  have x1 := pow_add_pow_le3 h37 (mul_le_pow_add3 (mul_le_pow_add3 r2 oneVarsVariable) (le138 h36)) r1
  have field104 := pow_add_pow_le3 h37 (mul_le_pow_add3 (mul_le_pow_add3 r2 (pow_add_pow_le3 h37 oneVarsVariable r1)) (le138 h29)) r1
  have h39 : (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * s) ≤ G^[5] s :=
    le_pow_add_one5 hG 4 (by norm_num) (mul_le_pow_add3 x1 (mul_le_pow_add3 field104 (le138 h35)))
  have h40 : G h6 ≤ G^[5] s := h19.trans (mono (by norm_num))
  have h41 : field77 ≤ G^[5] s := h17.trans (mono (by norm_num))
  have h42 : 2 ≤ a + G^[5] s + 2 := by omega
  have h43 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left h42 3
    norm_num at this
    exact this
  have x9 := le138 (a := a) h41
  have h44 : x3 ≤ G^[6] s := by
    rw [hg3]
    exact le_pow_add_one5 hG 5 (by norm_num) (pow_add_pow_le3 h42 (pow_add_pow_le3 h42 (pow_add_pow_le3 h42 (pow_add_pow_le3 h42
      (le138 h38) (le138 h40)) (mul_le_pow_add3 h43 (mul_le_pow_add3 x9 x9))) (mul_le_pow_add3 h43 x9)) h43)
  have h45 : G x3 ≤ G^[7] s := le_pow_add_one3 hG h44
  have h46 : (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * s) ≤ G^[7] s :=
    h39.trans (mono (by norm_num))
  have h47 : G x3 + (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * s) ≤ G^[8] s :=
    le_pow_add_one5 hG 7 (by norm_num) (pow_add_pow_le3 (by omega) (le138 h45) (le138 h46))
  exact (h47.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

theorem add_pow_mul_le {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem one_le_mul_and {P P' sz d arg23 bool : ℕ} {δ h6 : ℝ} (hP : 1 ≤ P)
    (h8 : 1 ≤ sz) (h9 : 1 ≤ (sz : ℝ) * δ) (h10 : 1 ≤ (P : ℝ) * h6)
    (h11 : P * (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * sz) ≤ P') :
    ∃ r3 : ℝ, 1 ≤ P' * r3 ∧ 0 < r3 ∧ r3 ≤ 1 ∧ r3 ≤ h6 ∧ 2 * d * arg23 * r3 ≤ h6 ∧
      ((d : ℝ) + 1) * bool * r3 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * sz) := ⟨_, rfl⟩
  have h14 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h15 : (0 : ℝ) < B := by exact_mod_cast h14
  have h16 : (B : ℝ) = P * (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * sz) := by
    rw [hB]; push_cast; ring
  have h17 : 0 < h6 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have h18 : (1 : ℝ) ≤ sz := by exact_mod_cast h8
  have h19 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * bool + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h18
  have h20 : (1 : ℝ) ≤ P * (2 * d * arg23 + 1) :=
    one_le_mul_of_one_le_of_one_le h19 (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ h6 / (2 * d * arg23 + 1) := by
    rw [div_le_div_iff₀ h15 (by positivity), one_mul, h16]
    have h1 : (1 : ℝ) * (2 * d * arg23 + 1) * 1 ≤
        (P * h6) * (2 * d * arg23 + 1) * ((2 * (d + 1) * bool + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self h17.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ h15, one_mul]
    exact_mod_cast hB ▸ h11
  · rw [div_le_one h15]; exact_mod_cast h14
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * bool + 1) := by
      rw [div_le_div_iff₀ h15 (by positivity), one_mul, h16]
      have h1 : (1 : ℝ) * (2 * (d + 1) * bool + 1) * 1 ≤
          (P * (2 * d * arg23 + 1)) * (2 * (d + 1) * bool + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
end ExplicitBounds2.NS393.Zero4
