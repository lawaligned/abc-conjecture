import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.V.FieldCharImpAlgOfSize.LogPlusPowEqMul
import Arithmetic.ExplicitBounds.NSAddCardAdd.ImpDivDegree

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open Arithmetic2.V.FieldCharImpAlgOfSize Arithmetic2.V.FieldCharImpAlgOfSize.NSAbsInlEq2 Arithmetic2.V.FieldCharImpAlgOfSize.NSEqGtEval
open Arithmetic2.V.EffectiveForm
open Fintype (card)

private theorem existsMv3 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ R y) (hR : R ≤ R') :
        NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem existsMv_mul_eq_gt (f3 : NSDominates.FieldCharImpAlgOfSize.FieldNumberFieldIdeal) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : FintypeZeroLt G) (algebra : NSAddCardAdd.ZeroLtImp2 G)
    (short : NSAddCardAdd.FintypeDecidableEqExists G)
    (bound : NSAddCardAdd.MvPolynomialBounded2ImpCommRingImp G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g n2 W₀ n3 T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (h6 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h8 : r ≤ r₁) (h9 : (short d (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)).choose ≤ n2)
    (h10 : W₀ = κ * k + n2 + 2)
    (h11 : n3 = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * n3 + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * n3 + W₀ +
      Fintype.card (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) * W₀ +
      (Fintype.card (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (h14 : 0 < k')
    (h15 : 0 < ρ) (h16 : ρ ≤ 1) (h17 : ρ ≤ r / (4 * (n2 + 1)))
    (h18 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (h19 : ρ ≤ (wide d
      (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ))
      (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
          (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) n (d + 1) k' hn h14).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NSDominates.FieldCharImpAlgOfSize.DiscrLeMul den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * Arithmetic2.logPlus (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (ModP.Fbar p),
        NSEq.eval₂HomMapAlgebraMapEqGt p _ n (β := β) (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) den) ≠ 0 →
        NSDominates.FieldCharImpAlgOfSize.ExistsSubmoduleLe p _ n (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) den)
            (fun l => NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M h20 hγ' hu hK
  have := Fintype.ofFinite σ
  have field133 := NSDominates.FieldCharImpAlgOfSize.fieldNumber69
  obtain ⟨x2, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β
          (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ))
    (absInlEq10 den num e u a E Subtype.val q) (g + 1)
    (NSAddCardAdd.NSImpDivDegree.bounded2_add_one_absInl den num e u Subtype.val hg1 h6 hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)).choose_spec
  generalize (short d (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)).choose = x3 at h9 hC
  obtain ⟨h22, h24⟩ :=
    (wide d (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ))
      (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
          (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) n (d + 1) k' hn h14).choose_spec
  generalize (wide d (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ))
    (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
        (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) n (d + 1) k' hn h14).choose = ρ'
    at h19 h22 h24
  classical
  have h25 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h22) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' h19
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) with hm
  by_contra h26
  have h27 : 1 ≤ oneAddLog4 F := (field133 F).1
  have h28 : 1 ≤ ρ * J := h27.trans h20.discr
  have h29 : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h h15.le
    linarith
  have h30 : ρ * J ≤ J := mul_le_of_le_one_left h29.le h16
  have hJ1 : 1 ≤ J := h28.trans h30
  have h33 : oneAddLog4 F ≤ J := h20.discr.trans h30
  have h34 : ¬ NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ (r * J) fun i => z (.inl (e i)) := fun h =>
    h26 (existsMv3 h (mul_le_mul_of_nonneg_right h8 h29.le))
  have h35 : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h35
  have h36 : k ≤ k' := by omega
  have h37 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have h38 : ∀ l, logMaxOne (z l) ≤ k * J := fun l =>
    (h20.size l).1.trans (mul_le_mul_of_nonneg_right (h20.size l).2 h29.le)
  have h39 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (zero_le_logMax3 field133 (z l)).trans (h20.size l).1) h29
  set D : 𝓞 F := field3 c (z ∘ Sum.inl) den with hD
  have h40 : eval (z ∘ Sum.inl) (NSDominates.FieldCharImpAlgOfSize.specialize c den) = D := eval_specialize_eq_field c _ den
  have hD0 : D ≠ 0 := h20.fieldCompInl
  have h41 : logMaxOne D ≤ G g * ((k + 1) * J) :=
    have h42 : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := h20.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := h38 (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, x4, h43, h44⟩ := NSAddCardAdd.NSImpDivDegree.ne_zero_and_mul_and f3 D hD0
  rw [hd] at h43 h44
  set 𝓞1 : 𝓞 F := ζ * D with x5
  have h45 : 𝓞1 ≠ 0 := mul_ne_zero x4 hD0
  set U : 𝓞 F := z (.inl u) ^ a * 𝓞1 ^ E with hU
  set y : (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have h46 : ∀ b, logMaxOne (y b) ≤ κ * k * J := fun b => by
    have := logMax_eval_monomial_one field133 b.1 (fun s => z (.inl (e s))) (k * J) (fun s => h38 _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, x6, x7⟩ := NSAddCardAdd.NSImpDivDegree.one_le_and_le
      (r * J + κ * k * J + n2 * oneAddLog4 F) (by positivity)
  have h47 : (n2 : ℝ) * oneAddLog4 F ≤ r * J / 4 := by
    have h1 : (n2 : ℝ) * oneAddLog4 F ≤ n2 * (ρ * J) :=
      mul_le_mul_of_nonneg_left h20.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (n2 + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp h17
    have h3 := mul_le_mul_of_nonneg_right h2 h29.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) → 𝓞 F, (∀ i, logMaxOne (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => eq_zero32 field133 κ (r * J) (by positivity) _ h34 cc hc hs
  obtain ⟨t, v, x8, x9⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) h46
    (by linarith [mul_le_mul_of_nonneg_right h9 (by linarith : (0 : ℝ) ≤ oneAddLog4 F)]) hind
  set mm : (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) →
      (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with x10
  have h48 : logMaxOne (w : 𝓞 F) = Real.log w := by
    have := logMax_eq_logPlus field133 (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, Arithmetic2.logPlus]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, logMaxOne (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (x9 b i).1
    have h2 : x3 * oneAddLog4 F ≤ n2 * oneAddLog4 F := mul_le_mul_of_nonneg_right h9 (by linarith)
    change logMaxOne (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have h49 : (W₀ : ℝ) = κ * k + n2 + 2 := by rw [h10]; push_cast; ring
  have h50 : r * J + κ * k * J + n2 * J + J ≤ W₀ * J := by
    rw [h49]
    have := mul_le_of_le_one_left h29.le hr1
    linarith
  have h51 : (n2 : ℝ) * oneAddLog4 F ≤ n2 * J := mul_le_mul_of_nonneg_left h33 (Nat.cast_nonneg _)
  have h52 : Real.log w ≤ W₀ * J := by linarith
  have h53 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + n2 * oneAddLog4 F := by positivity
    linarith
  have h54 : (n3 : ℝ) = G g * (k + 1) + 2 * d := by rw [h11]; push_cast; ring
  have h55 : logMaxOne D ≤ n3 * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [h54]
    linarith
  have h56 : logMaxOne 𝓞1 ≤ n3 * J := by
    have : logMaxOne D + 2 * d * oneAddLog4 F ≤ n3 * J := by
      rw [h54]
      linarith [mul_le_mul_of_nonneg_left h33 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have h57 : logMaxOne ζ ≤ d * n3 * J := by
    have h1 := logMax_le_logMax_mul_add_finrank_sub field133 ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * logMaxOne D ≤ ((d : ℝ) - 1) * (n3 * J) :=
      mul_le_mul_of_nonneg_left h55 (by linarith)
    linarith
  have h58 : logMaxOne U ≤ a * k * J + E * n3 * J := by
    have h1 := logMax_mul_le_logMax_add_logMax field133 (z (.inl u) ^ a) (𝓞1 ^ E)
    have h2 := logMax_pow_le_mul_logMax field133 (z (.inl u)) a
    have h3 := logMax_pow_le_mul_logMax field133 𝓞1 E
    have h4 : (a : ℝ) * logMaxOne (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (h38 _) (by positivity)
    have h5 : (E : ℝ) * logMaxOne 𝓞1 ≤ E * (n3 * J) := mul_le_mul_of_nonneg_left h56 (by positivity)
    linarith
  have h59 : ∀ b i, logMaxOne (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le h29.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * n3 + 2 * W₀ := by rw [hT]; push_cast; ring
  have h60 : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * n3 * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ n3 * J ∧ 0 ≤ d * n3 * J ∧ 0 ≤ E * n3 * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set x11 := absInlEq7 z ζ 𝓞1 U (w : 𝓞 F) t v y with hzx
  have h61 : ∀ x, logMaxOne (x11 (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change logMaxOne ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change logMaxOne 𝓞1 ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change logMaxOne U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change logMaxOne (w : 𝓞 F) ≤ T * J
        rw [h48]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change logMaxOne (t b) ≤ T * J
      have := (x9 b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change logMaxOne (v b i) ≤ T * J
      have := (x9 b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change logMaxOne (mm b i) ≤ T * J
      have := h59 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set x12 : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) → ℝ :=
    Sum.elim τ (fun x => logMaxOne (x11 (.inr x)) / J) with h62
  have h63 : x12 (.inr (.inl 3)) = Real.log w / J := by
    change logMaxOne (w : 𝓞 F) / J = _
    rw [h48]
  have h64 : x12 (.inr (.inl 1)) = logMaxOne 𝓞1 / J := rfl
  have h65 : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have h66 : ∀ l, 0 ≤ x12 l ∧ x12 l ≤ T := by
    rintro (l | x)
    · exact ⟨h39 l, (h20.size l).2.trans h65⟩
    · exact ⟨div_nonneg (zero_le_logMax3 field133 _) h29.le, (div_le_iff₀ h29).mpr (h61 x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
          (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) =>
    NSDominates.FieldCharImpAlgOfSize.specialize c (absInlEq10 den num e u a E Subtype.val q) with h8
  have h67 : ∀ l, eval (z ∘ Sum.inl) (NSDominates.FieldCharImpAlgOfSize.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (NSDominates.FieldCharImpAlgOfSize.specialize c (num l)) :=
    fun l => by rw [eval_specialize_eq_field, eval_specialize_eq_field]; exact h20.rel l
  have h68 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, logMaxOne ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval x11 (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) h28 (fun j => h20.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp h19
      have h3 := mul_le_mul_of_nonneg_right h2 h29.le
      linarith
    · have := eval_absInl_mul_eval (NSDominates.FieldCharImpAlgOfSize.specialize c den)
        (fun l => NSDominates.FieldCharImpAlgOfSize.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v h67 q
      rw [h40] at this
      change eval x11 (NSDominates.FieldCharImpAlgOfSize.specialize c (absInlEq10 den num e u a E Subtype.val q)) = 0
      rw [specialize_absInl_eq_absInl]
      exact this
  set P : 𝓞 F := 𝓞1 * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have h69 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := h69
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h45 hD0) hw0) x8
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have h70 : M' ≠ 0 := mul_ne_zero h20.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have h71 : Arithmetic2.logPlus M' ≤ k' * J := by
    have h1 := logPlus_mul_le_logPlus_add_logPlus M (Algebra.norm ℤ P)
    have h2 := logPlus_norm_le_finrank_mul_logMax field133 P
    rw [hd] at h2
    have h3 := logMax_mul_le_logMax_add_logMax field133 (𝓞1 * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := logMax_mul_le_logMax_add_logMax field133 (𝓞1 * D) (w : 𝓞 F)
    have h5 := logMax_mul_le_logMax_add_logMax field133 𝓞1 D
    have h72 := logMax_det_le_mul_add field133 (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => h59 b i)
    rw [← hm] at h72
    have h7 : logMaxOne P ≤ 2 * n3 * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [h48] at h4
      simp only [hP]
      linarith
    have h73 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h74 : (d : ℝ) * logMaxOne P ≤ d * (2 * n3 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h75 : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) h29.le
    have h76 : (K₁ : ℝ) * J =
        k * J + d * (2 * n3 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := h20.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have h77 : Real.log w / J ≤ W₀ := (div_le_iff₀ h29).mpr h52
  have h78 : r ≤ Real.log w / J := (le_div_iff₀ h29).mpr h53
  set x13 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * x12 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * x12 (.inr (.inl 3)))
    with h79
  have arg18 : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * x12 (.inr (.inl 3)) := fun i => by
    rw [h63]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have h81 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ x13 j ∧
      x13 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (Arithmetic2.logPlus (Algebra.norm ℤ (x11 ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have h82 : 0 ≤ logMaxOne 𝓞1 / J := div_nonneg (zero_le_logMax3 field133 _) h29.le
      have h83 : x11 (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (logMaxOne 𝓞1 / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (logMaxOne 𝓞1 / J)) + 1 / k' ≤ Arithmetic2.logPlus (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [h79, h64] using hB, by simpa [h79, h64, h83] using hA'⟩
      have h84 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [Arithmetic2.logPlus, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have h85 : Algebra.norm ℤ 𝓞1 ≠ 0 := Algebra.norm_ne_zero_iff.mpr h45
      have h86 : Arithmetic2.logPlus (Algebra.norm ℤ U) =
          a * Arithmetic2.logPlus (Algebra.norm ℤ (z (.inl u))) + E * Arithmetic2.logPlus (Algebra.norm ℤ 𝓞1) := by
        rw [hU, map_mul, map_pow, map_pow, logPlus_mul_eq_logPlus (pow_ne_zero _ h84) (pow_ne_zero _ h85),
          logPlus_pow_eq_mul h84, logPlus_pow_eq_mul h85]
      rw [h86, le_div_iff₀ h29]
      have h87 : ((d : ℝ) * (γ' + E * (logMaxOne 𝓞1 / J)) + 1 / k') * J =
          d * γ' * J + d * E * logMaxOne 𝓞1 + J / k' := by
        field_simp
      rw [h87]
      have h1 : (d : ℝ) * E * logMaxOne 𝓞1 ≤ d * E * (logMaxOne D + 2 * d * oneAddLog4 F) :=
        mul_le_mul_of_nonneg_left h43 (by positivity)
      have h2 : (E : ℝ) * (d * (logMaxOne D - 2 * d * oneAddLog4 F)) ≤ E * Arithmetic2.logPlus (Algebra.norm ℤ 𝓞1) :=
        mul_le_mul_of_nonneg_left h44 (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * oneAddLog4 F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left h20.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h18
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 h29.le
        linarith [mul_nonneg h15.le h29.le]
      have h72 : J / k' ≤ J / 2 := div_le_div_of_nonneg_left h29.le (by norm_num) h37
      linarith
    · have h88 : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h79]
      have h89 : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h88)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => arg18 i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (Arithmetic2.logPlus (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have h90 : Arithmetic2.logPlus (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [h69, logPlus_pow_eq_mul (by exact_mod_cast (by omega : w ≠ 0)), Arithmetic2.logPlus]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [h90, Finset.sum_range_succ, h63]
      simp only [h63] at arg18
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left h77 (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have h91 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [h91] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h88.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h92 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have h72 : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, h92, h72]
  obtain ⟨p, hp, x14, x15, hkp, hnorm, x16⟩ := h24 F hd J x11 rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) x12
    x13 M' (h20.discr.trans (mul_le_mul_of_nonneg_right (h19.trans (div_le_self h25.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) h29.le))
    (by
      rintro (l | x)
      · exact ⟨(h20.size l).1, (h20.size l).2.trans (by exact_mod_cast h36)⟩
      · refine ⟨le_of_eq (by simp only [h62, Sum.elim_inr]; field_simp), ?_⟩
        exact (h66 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    h68 h81 h70 h71
  have := hp
  have h93 : ∀ i, WittVector.constantCoeff (x14 i P) ≠ 0 := by
    intro i h
    apply x15
    have h1 : WittVector.constantCoeff (∏ j, x14 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (ModP.Fbar p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (x14 i D) ≠ 0 := fun i => by
    have := h93 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => x14 i (z (.inl l))) (NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) den) = x14 i D :=
    fun i => by
      rw [eval_specialize_eq_field, hD, field_eq_field_eq]
      rfl
  have h94 : ∀ i, NSEq.eval₂HomMapAlgebraMapEqGt p (ModP.Fbar p) n (β := β)
      (NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := eq_gt_eval₂HomMapAlgebraMapEqGt_eq (K := ModP.Fbar p) (S := ModP.Fbar p) hn
      (NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) den) (fun l => x14 i (z l))
    rw [h0, map_zero] at h1
    have h2 : NSEq.eval₂HomMapAlgebraMap p (ModP.Fbar p) ((fun l => x14 i (z l)) ∘ Sum.inl)
        (NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) den) = x14 i D := by
      rw [← heval i]
      simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have h95 := x16
  have h96 : (fun q : (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
      (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (x14 q.2))
        (fun l => genPt p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β
            (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) × Fin d => n)
          (ModP.Fbar p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => genPt p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β
            (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) × Fin d => n)
          (ModP.Fbar p) (l, q.2))
        (NSDominates.FieldCharImpAlgOfSize.absInlEq (NSDominates.FieldCharImpAlgOfSize.specialize (x14 q.2 ∘ c) den)
            (fun l => NSDominates.FieldCharImpAlgOfSize.specialize (x14 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, h8, map_specialize_eq_specialize, specialize_absInl_eq_absInl]
  rw [h96] at h95
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (ModP.Fbar p) α β σ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)
    (fun i => NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) den)
        (fun i l => NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) (num l)) e u
    Subtype.val x12 γ' T s x13 (fun i => x2 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h66
    (fun b i => by
      change logMaxOne (mm b i) / J ≤ s
      rw [div_le_iff₀ h29, hs, sub_mul, div_mul_cancel₀ _ h29.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => x15 (dvd_mul_of_dvd_left h _)) (x14 i) (h94 i))
    (le_of_eq (by rw [h79]; simp))
    (fun j hj => le_of_eq (by rw [h79]; simp))
    (fun q => x14 q.2 (x11 q.1)) h95
  have hdet' : (Matrix.of fun b j => x14 i (x11 (.inr (.inr (.inr (b, j, true)))))).det =
      x14 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have x17 : x14 i 𝓞1 * eval
      (fun l => x14 i (z (.inl l))) (NSDominates.FieldCharImpAlgOfSize.specialize (x14 i ∘ c) den) *
      x14 i (w : 𝓞 F) * (Matrix.of fun b j => x14 i (x11 (.inr (.inr (.inr (b, j, true)))))).det =
      x14 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact h93 i (by rw [← x17]; exact hi)

end ExplicitBounds2.NS393.Zero4
