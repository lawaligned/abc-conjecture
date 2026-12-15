import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.NSDominates.ExistsMvMul
import Arithmetic.ExplicitBounds.NSEqAbsNorm.SumInfinitePlaceMultMul

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib NumberField Module _root_.AbcStatement2 Height Arithmetic2.V.EffectiveForm
open Fintype (card)

private theorem mul_add_one_pow3 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneAndAddPow a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold addPowAdd
  have h6 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h6

private theorem add_le3 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneAndAddPow a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem pow_le_pow3 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneAndAddPow a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (add_le3 h _))

private theorem elim_one_mul_le {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (h6 : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, h6]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem le_mul3 {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (tendstoAtTop : Y * z ≤ J) : z ≤ ρ * J := by
  have h6 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY h6) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left tendstoAtTop h6

private theorem zero_le12 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sub_le_log_add {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement2.ht (x - y) ≤ Real.log 2 + AbcStatement2.ht x + AbcStatement2.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcStatement2.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem addCard {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B} {g g₁ : ℕ} (h : NSAddCardAdd.AddCardAdd g 𝓜) (hg : g ≤
        g₁) : NSAddCardAdd.AddCardAdd g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, NatDegreeLeAndBounded2Coeff g q → NatDegreeLeAndBounded2Coeff g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem boundedAnd {γ ι ζ φ : Type} {𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ} {g g₁ : ℕ}
    (h : NSAddCardAdd.Bounded2AndNatDegree g 𝒜) (hg : g ≤ g₁) :
        NSAddCardAdd.Bounded2AndNatDegree g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, NatDegreeLeAndBounded2Coeff g q → NatDegreeLeAndBounded2Coeff g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem pred14 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : ImpOptionImp Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.Pred13 g) (hg : g ≤ g₁) : 𝒞.Pred13 g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem predImp8 : PredImpFintypeMv := by
  intro a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize hs hn
    hgen F _ _ hdim J c t ϑ v u f₀ f₁ tendstoAtTop x2 hI h6 fn94 hu hinf hfin horder
  have h8 := step.1
  set d := finrank ℚ F with h9
  obtain ⟨D, x3, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn (by omega)
  set b : ℕ := g * (D * g ^ 2 * d + 1) with h10
  obtain ⟨x4, -⟩ := hvalid.2.2
  have x5 := hsize.1
  set N := G g with hN
  have h11 : g ≤ N := (by omega : g ≤ a + g + 2).trans (add_le3 h8 g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (add_le3 h8 g)
  have h14 : d ≤ N + 1 := by omega
  have h15 : b ≤ 2 * (N + 1) ^ 6 := by
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) := by
      rw [h10]
      gcongr
      · omega
      · omega
      · omega
      · exact Nat.one_le_pow _ _ (by omega)
    have h5 : (N + 1) ^ 5 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) =
        (N + 1) ^ 5 + (N + 1) ^ 6 := by ring
    omega
  have h16 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hg₁ : g + b + D ≤ G N := by
    have := mul_add_one_pow3 h8 N
    omega
  set M := G (G N) with hM
  have h17 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (add_le3 h8 _)
  set E := G (g + b) with hE
  have h18 : E ≤ M := h8.1 (by omega)
  have h19 : g < E := (by omega : g < a + (g + b) + 2).trans_le (add_le3 h8 _)
  set g' := G M with hg'
  have h20 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (add_le3 h8 _)
  have x6 := mul_add_one_pow3 h8 M
  have h22 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h24 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have h25 : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have h26 : G g' ≤ G' g := by
    have h27 := pow_le_pow3 h8 (by norm_num : 5 ≤ 9) g
    exact h27.trans (step.2 g)
  have h28 : E ≤ G' g := by
    have h29 : G^[3] g ≤ G^[9] g := pow_le_pow3 h8 (by norm_num) g
    exact h18.trans (h29.trans (step.2 g))
  obtain ⟨𝒜, hcov, x7, x8, x9⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (addCard hvalid.2.2 (by omega)) (pred14 hsize (by omega)) (by omega)
  have hcov' : NSAddCardAdd.Bounded2AndNatDegree g' 𝒜 := boundedAnd hcov ((h8.1
      hg₁).trans (by omega))
  have h30 : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', MemAevalEq I c' → ExistsFinImpAlgFbar 𝒜 p n E
      E c' :=
    fun p _ hp c' hc' => x8 p n E c' (hD b p hp c' hc' (hgen p (h19.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with h33
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [h33]; exact_mod_cast this
  have h34 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, x10⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E d g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (x7 I hvalid.1) h30 h25 hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ h34.ne').symm)
  obtain ⟨-, hinv, h35, -, -⟩ := hvalid.1 F c t ϑ v hI h6.1 h6.2.1 h6.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have h36 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI h6.1 h6.2.1 h6.2.2).1
  have h37 : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h38 : ∀ f, 𝒞.mul2 v u f ≠ 0 := fun f => mul_ne_zero (h37 _) (Units.ne_zero _)
  obtain ⟨hD0, x11, hz, hβ⟩ := x9 F c t ϑ v u h6
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))
  have h39 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have h40 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ h39
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le h40
      (by linarith : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    linarith
  have h41 : 0 ≤ J := by linarith
  have h42 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ h39 h26
  have h43 : (0 : ℝ) < d := by rw [h9]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h44 : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [h33]; linarith) h41
  have h45 : 1 * J ≤ ExplicitBounds2.subSumInfinitePlace
      (fun f => field8 c x ϑ (𝒜.β f) / field3 c x 𝒜.D) a' b' := by
    have h46 : (fun f => field8 c x ϑ (𝒜.β f) / field3 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.mul2 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [h46, NSDominates.subSum_pow_mul_pow (fun f : ψ × Φ => 𝒞.mul2 v u f.1) (fun f => v f.2)
      (fun f => h38 _) (fun f => h37 _) b D a' b']
    have hS : ExplicitBounds2.subSumInfinitePlace
        (fun f : ψ × Φ => 𝒞.mul2 v u f.1) a' b' = ExplicitBounds2.subSumInfinitePlace (𝒞.mul2 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ ExplicitBounds2.subSumInfinitePlace (fun f : ψ × Φ => v f.2) a' b' := by
      have := ExplicitBounds2.NSEqAbsNorm.sum_infinitePlace_mult_mul2 v h37 y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := fn94 f
        rw [AbcStatement2.ht, ← h9, div_le_iff₀ h43] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have h47 : (b : ℝ) = g * (D * g ^ 2 * d + 1) := by rw [h10]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 * d := by positivity
    have h1 : (D * g ^ 2 * d + 1) * J ≤ (b : ℝ) * ExplicitBounds2.subSumInfinitePlace (𝒞.mul2 v u) f₀ f₁ := by
      rw [h47]
      calc ((D : ℝ) * g ^ 2 * d + 1) * J
          ≤ (D * g ^ 2 * d + 1) * (g * ExplicitBounds2.subSumInfinitePlace (𝒞.mul2 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 * d + 1) * ExplicitBounds2.subSumInfinitePlace (𝒞.mul2 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * ExplicitBounds2.subSumInfinitePlace
        (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * d * J := by ring
    have h4 : ((D : ℝ) * g ^ 2 * d + 1) * J = D * g ^ 2 * d * J + J := by ring
    linarith
  have hdisc : 1 + Real.log |(discr F : ℝ)| ≤ ρ * J := le_mul3 h42 hXY hρ (by linarith) tendstoAtTop
  have h48 : ∀ j, AbcStatement2.ht (c j) ≤ ρ * J :=
    fun j => le_mul3 h42 hXY hρ (zero_le12 _) (x2 j)
  have hxC : ∀ l, AbcStatement2.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcStatement2.ht (t i) ≤ C * J
      rw [← h35 i]
      exact (fn94 _).trans h44
    · exact (hu j).trans h44
  have h49 : AbcStatement2.ht ϑ ≤ C * J := by
    rw [← h36]
    have h1 := sub_le_log_add (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := fn94 a₁
    have h4 := fn94 a₂
    rw [h33]
    linarith
  have h50 : ∀ f, field8 c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (h38 f.1)) (pow_ne_zero _ (h37 f.2)) h1.symm
  have h51 : ∀ (w : FinitePlace F) i, w (field8 c x ϑ (𝒜.z (b' w) i) / field3
      c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact elim_one_mul_le (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have h52 :
      ∀ (w : InfinitePlace F) i, w (field8 c x ϑ (𝒜.z (a' w) i) / field3 c x
          𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact elim_one_mul_le (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, h53, h54, x12, x13⟩ :=
    x10 F h9.symm J c x ϑ a' b' hdisc hI h48 hxC h49 hD0 x11 h50 h51 h52 h45
  exact ⟨H, h53, h54.trans h28, fun α => (x12 α).trans_eq (inv_mul_eq_div _ _), x13⟩

end ExplicitBounds2.NS393.Zero4
