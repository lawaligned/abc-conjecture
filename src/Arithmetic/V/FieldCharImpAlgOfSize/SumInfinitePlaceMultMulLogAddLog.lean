import Arithmetic.V.FieldCharImpAlgOfSize.LogAbsNormSpanRange
import Arithmetic.V.FieldCharImpAlgOfSize.LogMaxLe

section

noncomputable section
namespace Arithmetic2.V.FieldCharImpAlgOfSize.NSExpDivLe
open NumberField Module AbcStatement2 Height
open Arithmetic2.V.FieldCharImpAlgOfSize.NSEqOne Arithmetic2.V.FieldCharImpAlgOfSize.NSExpSubLe

variable {F : Type} [Field F] [NumberField F]

theorem exp_div_le_sum {φ : Type} [Fintype φ] (v : InfinitePlace F) (t : φ → F) (f₀ : φ) (c : ℝ)
    (h0 : Real.exp c ≤ v (t f₀)) (h1 : ∀ f ≠ f₀, v (t f) ≤ Real.exp c / (2 * Fintype.card φ)) :
    Real.exp c / 2 ≤ v (∑ f, t f) := by
  classical
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  set R := ∑ f ∈ Finset.univ.erase f₀, t f with hR
  have hsplit : ∑ f, t f = t f₀ + R := (Finset.add_sum_erase _ _ (Finset.mem_univ f₀)).symm
  have h6 : v (t f₀) ≤ v (∑ f, t f) + v R := by
    have e : t f₀ = ∑ f, t f + -R := by rw [hsplit]; ring
    calc v (t f₀) = v.1 (∑ f, t f + -R) := by rw [InfinitePlace.coe_apply, ← e]
      _ ≤ v.1 (∑ f, t f) + v.1 (-R) := v.1.add_le _ _
      _ = v (∑ f, t f) + v R := by rw [AbsoluteValue.map_neg]; rfl
  have h8 : v R ≤ Real.exp c / 2 := by
    calc v R = v.1 (∑ f ∈ Finset.univ.erase f₀, t f) := rfl
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v.1 (t f) := v.1.sum_le _ _
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum fun f hf => h1 f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ f : φ, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = Real.exp c / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  linarith

theorem sum_infinitePlace_mult_mul_log_add_log {ζ φ : Type} [Fintype ζ] [Fintype φ] (A : ℕ) (z : φ → ζ → F)
    (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (hzb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) (hβ : ∀ f, β f ≠ 0) (Θ E : F) (hΘ : Θ ≠ 0)
    (hE : E ≠ 0) (n' : φ → 𝓞 F) (hn' : ∀ f, n' f ≠ 0) (m : φ → Option ζ → 𝓞 F)
    (hm0 : ∀ f, m f none = n' f) (hm : ∀ f i, (m f (some i) : F) = n' f * z f i)
    (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h6 : (L₀ : F) = E * Θ) (hL : ∀ f, (L f : F) = E * n' f ^ A / β f)
    (eq62 : Ideal (𝓞 F))
    (h8 : Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
      Ideal.absNorm eq62 = Ideal.absNorm (Ideal.span {L₀})) :
    ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) + ExplicitBounds2.subSumInfinitePlace β a b
      - A * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      Real.log (Ideal.absNorm eq62) := by
  classical
  have h9 : ∀ f, (n' f : F) ≠ 0 := fun f h => hn' f (by exact_mod_cast h)
  have h10 : L₀ ≠ 0 := fun h => mul_ne_zero hE hΘ (by rw [← h6, h]; simp)
  obtain ⟨S1, hS1⟩ := eq_one3 β hβ
  obtain ⟨x2, hS2⟩ := eq_one3 (fun f => (n' f : F)) h9
  obtain ⟨x3, x4⟩ := eq_one3 (fun _ : Unit => Θ) (fun _ => hΘ)
  obtain ⟨x5, x6⟩ := eq_one3 (fun _ : Unit => E) (fun _ => hE)
  set S := S1 ∪ x2 ∪ x3 ∪ x5 with hS
  have h11 : ∀ w ∉ S, ∀ f, w (β f) = 1 := fun w hw => hS1 w (by simp [hS] at hw; tauto)
  have hSn : ∀ w ∉ S, ∀ f, w (n' f : F) = 1 := fun w hw => hS2 w (by simp [hS] at hw; tauto)
  have h14 : ∀ w ∉ S, w Θ = 1 := fun w hw => x4 w (by simp [hS] at hw; tauto) ()
  have hSE : ∀ w ∉ S, w E = 1 := fun w hw => x6 w (by simp [hS] at hw; tauto) ()
  have h15 : ∀ w ∉ S, w (L₀ : F) = 1 := fun w hw => by rw [h6, map_mul, hSE w hw, h14 w hw, one_mul]
  have h16 : ∀ w : FinitePlace F, 0 < w Θ := fun w => FinitePlace.pos_iff.mpr hΘ
  have pE : ∀ w : FinitePlace F, 0 < w E := fun w => FinitePlace.pos_iff.mpr hE
  have pβ : ∀ (w : FinitePlace F) f, 0 < w (β f) := fun w f => FinitePlace.pos_iff.mpr (hβ f)
  have h17 : ∀ (w : FinitePlace F) f, 0 < w (n' f : F) := fun w f => FinitePlace.pos_iff.mpr (h9 f)
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  have hgg := log_absNorm_span_range x none h10 S h15
  have h18 := log_absNorm_span_range (fun _ : Unit => L₀) () h10 S h15
  rw [Set.range_const] at h18
  simp only [ciSup_const] at h18
  have hmn : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) =
      - ∑ w ∈ S, Real.log (⨆ j, w (m f j : F)) := fun f =>
    log_absNorm_span_range (m f) none (by rw [hm0]; exact hn' f) S (fun w hw => by rw [hm0]; exact hSn w hw f)
  have h19 : Ideal.absNorm (Ideal.span (Set.range x)) ≠ 0 := by
    intro h; rw [h, zero_mul] at h8
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp h8.symm)
  have h20 : Ideal.absNorm eq62 ≠ 0 := by
    intro h; rw [h, mul_zero] at h8
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp h8.symm)
  have h22 : Real.log (Ideal.absNorm eq62) =
      Real.log (Ideal.absNorm (Ideal.span {L₀})) - Real.log (Ideal.absNorm (Ideal.span (Set.range x))) := by
    rw [← h8]; push_cast
    rw [Real.log_mul (by exact_mod_cast h19) (by exact_mod_cast h20)]; ring
  have h24 : ∀ (w : FinitePlace F) f, 0 < w (L f : F) := fun w f => by
    rw [hL]
    exact FinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero hE (pow_ne_zero _ (h9 f))) (hβ f))
  have h25 : ∀ w : FinitePlace F, w (L (b w) : F) ≤ ⨆ o, w (x o : F) := fun w =>
    le_ciSup (f := fun o => w (x o : F)) (Set.finite_range fun o => w (x o : F)).bddAbove (some (b w))
  have h26 : ∀ w : FinitePlace F, Real.log (w (L (b w) : F)) - Real.log (w (L₀ : F)) =
      A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) := fun w => by
    rw [hL, h6, map_div₀, map_mul, map_mul, map_pow,
      Real.log_div (mul_pos (pE w) (pow_pos (h17 w _) _)).ne' (pβ w _).ne',
      Real.log_mul (pE w).ne' (pow_pos (h17 w _) _).ne', Real.log_mul (pE w).ne' (h16 w).ne', Real.log_pow]
    ring
  have h27 : ∀ w : FinitePlace F, (⨆ j, w (m (b w) j : F)) = w (n' (b w) : F) := fun w => by
    apply le_antisymm
    · apply ciSup_le
      intro j
      cases j with
      | none => rw [hm0]
      | some i => rw [hm, map_mul]; exact mul_le_of_le_one_right (h17 w _).le (hzb w i)
    · have h := le_ciSup (f := fun j => w (m (b w) j : F))
        (Set.finite_range fun j => w (m (b w) j : F)).bddAbove none
      simpa [hm0] using h
  have h28 : ∀ (w : FinitePlace F) f, Real.log (⨆ j, w (m f j : F)) ≤ 0 := fun w f =>
    Real.log_nonpos ((apply_nonneg w _).trans (le_ciSup (f := fun j => w (m f j : F))
        (Set.finite_range fun j => w (m f j : F)).bddAbove none))
      (ciSup_le fun j => le_one12 w (m f j))
  have hn_ge : ∀ w : FinitePlace F, ∑ f, Real.log (⨆ j, w (m f j : F)) ≤ Real.log (w (n' (b w) : F)) :=
    fun w => by
      rw [← h27 w]
      have h := Finset.single_le_sum (f := fun f => -Real.log (⨆ j, w (m f j : F)))
        (fun f _ => neg_nonneg.mpr (h28 w f)) (Finset.mem_univ (b w))
      simp only [Finset.sum_neg_distrib] at h
      linarith
  have x7 := sum_infinitePlace_mult_mul hΘ S h14
  have horder : ExplicitBounds2.subSumInfinitePlace β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    unfold ExplicitBounds2.subSumInfinitePlace
    congr 2
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Finset.mem_coe]
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [h11 w h (b w), Real.log_one])
  have h29 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) ≤
      Real.log (Ideal.absNorm eq62) := by
    rw [h22, hgg, h18]
    have h1 : ∀ w ∈ S, A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) ≤
        Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F)) := fun w _ => by
      rw [← h26 w]
      have h := Real.log_le_log (h24 w (b w)) (h25 w)
      linarith
    calc _ ≤ ∑ w ∈ S, (Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F))) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_sub_distrib]; ring
  have hnS : -(∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f))))) ≤
      ∑ w ∈ S, Real.log (w (n' (b w) : F)) := by
    simp only [hmn]
    rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hn_ge w
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have e1 : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext v; ring
  have e2 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) =
      A * ∑ w ∈ S, Real.log (w (n' (b w) : F)) - ∑ w ∈ S, Real.log (w (β (b w))) -
        ∑ w ∈ S, Real.log (w Θ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [horder]
  nlinarith [h29, e1, e2, x7, mul_le_mul_of_nonneg_left hnS hA]

end Arithmetic2.V.FieldCharImpAlgOfSize.NSExpDivLe
