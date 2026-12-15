import Arithmetic.ExplicitBounds.NSDominates.LtOneImpLog
import Arithmetic.ExplicitBounds.NSEqAbsNorm.NeZeroAndLog
import Arithmetic.ExplicitBounds.NSEqAbsNorm.SumInfinitePlaceMultMul

noncomputable section

namespace ExplicitBounds2.NSDominates

open CoreLib CoreLib.JetTheory.Jet NumberField Module _root_.AbcStatement2 Height

theorem le_log_and_inv (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := ExplicitBounds2.NSEqAbsNorm.logHeight₁_le_finrank_mul F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement2.ht, Height.logHeight₁_inv] <;>
    rw [div_le_iff₀ hd] <;> linarith

variable {Φ F : Type} [Field F]

private theorem one_le4 (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (fn94 : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h1 : w (v f) * w (v (inv f)) = 1 := by rw [← map_mul, fn94, map_one]
  have h2 := hf (inv f)
  by_contra h
  push Not at h
  nlinarith [w.nonneg (v f), w.nonneg (v (inv f))]

private theorem eq_one4 (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (fn94 : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) (h1 : w (v f) ≤ 1)
    (g : Φ) : w (v g) = 1 := by
  have h2 : w (v g) * w (v (inv g)) = 1 := by rw [← map_mul, fn94, map_one]
  have h3 := (hf (inv g)).trans h1
  apply le_antisymm ((hf g).trans h1)
  nlinarith [mul_le_mul_of_nonneg_left h3 (w.nonneg (v g))]

private theorem le_one13 [NumberField F] (w : FinitePlace F) (m : ℕ) :
    w (m : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w) fun x y => w.add_le x y

private theorem posLog_eq_zero_or [NumberField F] (w : FinitePlace F) {x : F}
    (hx : x ≠ 0) :
    Real.posLog (w x) = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) := by
  obtain ⟨h2, x2⟩ := ExplicitBounds2.NSEqAbsNorm.eq_absNorm_asIdeal_pow_of_le_absNorm F w
  obtain ⟨e, he⟩ := x2 x hx
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by exact_mod_cast h2
  have h6 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Real.log_nonneg (by linarith)
  rcases le_or_gt (-e) 0 with h | h
  · left
    have hle : w x ≤ 1 := by rw [he]; exact zpow_le_one_of_nonpos₀ (by linarith) h
    exact max_eq_left (Real.log_nonpos (apply_nonneg w x) hle)
  · right
    have h8 : (1 : ℝ) ≤ ((-e : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -e)
    have h9 : Real.log (w x) =
        ((-e : ℤ) : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      rw [he, Real.log_zpow]
    have hnn : 0 ≤ Real.log (w x) := by rw [h9]; exact mul_nonneg (by linarith) h6
    rw [show Real.posLog (w x) = Real.log (w x) from max_eq_right hnn, h9]
    nlinarith

theorem fintypeMv3 : FintypeMvPolynomialZero := by
  intro γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b fn94
  classical
  have : Nonempty Φ := ⟨𝓜.field27 𝓜.root⟩
  have h6 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using fn94 g
  choose fa h8 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have h9 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    one_le4 w.1 𝓜.inv v fn94 (h8 w)
  have h10 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    one_le4 w.1 𝓜.inv v fn94 (hfb w)
  obtain ⟨hsupp, hsum⟩ := ExplicitBounds2.NSEqAbsNorm.support_finitePlace_eq_gt F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have h11 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have h14 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact Real.posLog_eq_log ((h10 w).trans (le_abs_self _))
  have h15 : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  have h16 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h17 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg h15
  set H := ∑ f, logHeight₁ (v f) with hH
  have x3 : ∑ᶠ w, n w ≤ H := by linarith
  have h18 : 0 ≤ H := by linarith
  have h19 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← h14 w, h0] at this
      exact lt_irrefl _ this
    exact eq_one4 w.1 𝓜.inv v fn94 (hfb w) h1 g
  have h20 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact posLog_eq_zero_or w (h6 _)
  obtain ⟨m, S, hm0, x4, hS, hnS, h22⟩ := ExplicitBounds2.NSEqAbsNorm.ne_zero_and_log F n A hA h11 h20
  have h24 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA
  have h25 : (0 : ℝ) < A := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊H / (A * Real.log 2)⌋₊ + 1 := ⟨_, rfl⟩
  have h26 : k ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
  have h27 : (k : ℝ) = (⌊H / (A * Real.log 2)⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hkle : k * Real.log 2 ≤ H / A + 1 := by
    have h1 := Nat.floor_le (div_nonneg h18 (by positivity : (0 : ℝ) ≤ A * Real.log 2))
    have h3 : H / (A * Real.log 2) * Real.log 2 = H / A := by field_simp
    have h28 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
    have h4 := mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ H / (A * Real.log 2) + 1 by linarith) h24.le
    linarith
  have h29 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let u : Bool → Fˣ := fun j =>
    cond j ((Units.mk0 (2 : F) two_ne_zero)⁻¹ ^ k) (Units.mk0 (m : F) h29)
  have h30 : ((u true : Fˣ) : F) = ((2 ^ k : ℕ) : F)⁻¹ := by simp [u]
  have h33 : ∀ j, ht (u j : F) ≤ 2 * H + 1 := by
    intro j
    cases j
    · have := (le_log_and_inv F m hm0).1
      change ht (m : F) ≤ 2 * H + 1
      linarith
    · rw [h30]
      have h1 := (le_log_and_inv F (2 ^ k) (pow_ne_zero _ two_ne_zero)).2
      have h2 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
        push_cast; exact Real.log_pow 2 k
      have h3 : H / A ≤ H := div_le_self h18 hA1
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : Fin3 Φ B s, κ.Pred6 l c W A ∧
      (∀ i, w (κ.tower2 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mul2 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.field27 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (k * Real.log 2) := by
    intro w
    have hw : w ((u true : Fˣ) : F) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [h30, map_inv₀, w.map_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h34 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two h26
    have hlt : w ((u true : Fˣ) : F) < 1 := by rw [hw]; exact inv_lt_one_of_one_lt₀ h34
    have h35 : -Real.log (w ((u true : Fˣ) : F)) = k * Real.log 2 := by
      rw [hw, Real.log_inv, neg_neg, Real.log_pow]
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) :=
      Real.posLog_eq_log ((h9 w).trans (le_abs_self _))
    have hle : Real.posLog (w (v (fa w))) ≤ H := by
      have h1 : (w.mult : ℝ) * Real.posLog (w (v (fa w))) ≤
          ∑ w' : InfinitePlace F, (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))) :=
        Finset.single_le_sum
          (f := fun w' : InfinitePlace F => (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
      have h2 : Real.posLog (w (v (fa w))) ≤ (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
        le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      linarith
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w ((u true : Fˣ) : F))
      rw [h35, ← hp]
      have h36 : H < A * (k * Real.log 2) := by
        have h1 := Nat.lt_floor_add_one (H / (A * Real.log 2))
        rw [← h27, div_lt_iff₀ (by positivity)] at h1
        linarith
      linarith
    obtain ⟨κ, hadm, x5, hg⟩ := (Fin3.lt_one_imp_log γ Φ B s 𝓜 l D c W A F w.1
      v u (a w) (fa w) true fn94 (h8 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, x5, ?_⟩
    have hg' : Real.log (w (κ.mul2 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.field27 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w ((u true : Fˣ) : F)) := hg
    rw [h35, ← hp] at hg'
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    linarith
  obtain ⟨x6, htS⟩ : ∃ x6 : FinitePlace F → ℝ,
      ∀ w, x6 w = if w ∈ S then -Real.log (w (m : F)) else 0 := ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : Fin3 Φ B s, κ.Pred6 l c W A ∧
      (∀ i, w (κ.tower2 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.field27 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * x6 w ≤
          -Real.log (w (κ.mul2 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.mul2 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, x2⟩ := ExplicitBounds2.NSEqAbsNorm.eq_absNorm_asIdeal_pow_of_le_absNorm F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := le_one13 w m
    have h37 : Real.log (w ((v (𝓜.field27 (b w)))⁻¹)) = -Real.log (w (v (𝓜.field27 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (h15 w)
    have hloc := Fin3.lt_one_imp_log γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w)
      false fn94 (hfb w) hm1
    by_cases h38 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w h38
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← h14 w]; exact hnA
      obtain ⟨κ, hadm, x5, hg⟩ := hloc.1 hlt hA'
      refine ⟨κ, hadm, x5, fun r hr0 _ => ?_, fun h _ => absurd h38 h⟩
      have hg' : Real.log (w (κ.mul2 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.field27 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← h14 w] at hg'
      rw [htS w, ite_eq_left h38, h37]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, x5, hg⟩ := hloc.2.1 hunit
        have hg' : Real.log (w (κ.mul2 𝓜 l D v u)) = l * Real.log (w (v (𝓜.field27 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, x5, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← h14 w] at hg'
          rw [htS w, ite_eq_right h38, h37]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := h19 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (h19 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w h38).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have h35 : -Real.log (w (m : F)) =
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← h14 w, h35]; exact hnA
        have h39 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e :=
          fun i => by
            obtain ⟨e, he⟩ := x2 _ (h6 (𝓜.fr (b w) i))
            exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, x5, hg⟩ := hloc.2.2 hlt hA' h39
        refine ⟨κ, hadm, x5, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.mul2 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.field27 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← h14 w, h35] at hg'
        rw [htS w, ite_eq_right h38, h37, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h33, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = h11.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold Arithmetic2.V.sumInfinitePlaceMult subSumInfinitePlace
  beta_reduce
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; first
    | exact (hb' w).2.2.2 h1 h0
    | have hu := h19 w h0
      rw [ite_eq_right (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one,
        sub_zero])
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI : ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).mul2 𝓜 l D v u)) ≤
      -(l * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((v (𝓜.field27 (a x)))⁻¹))) +
        (D + c + s) * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
        W * (finrank ℚ F * (k * Real.log 2)) := by
    rw [hd, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv]
    linarith
  have hF : ∑ w ∈ T, Real.log (w ((b' w).mul2 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.field27 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, x6 w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => ite_eq_left h
    linarith
  have x7 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, x6 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, ite_eq_right hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, ite_eq_left hw]
  have h40 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h41 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h42 : (0 : ℝ) ≤ D + c + s := by positivity
  have h2n : 2 * (∑ᶠ w, n w) / A ≤ 2 * H / A := div_le_div_of_nonneg_right (by linarith) h25.le
  have h43 : ∑ w ∈ T, x6 w ≤ finrank ℚ F * (2 * H / A + Real.log |(discr F : ℝ)|) := by
    rw [htT]
    exact h22.trans (mul_le_mul_of_nonneg_left (by linarith) h40)
  have x8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle h40) h41
  have x9 := mul_le_mul_of_nonneg_left h43 h41
  have h44 : (D + c + s) * (∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
      ∑ w ∈ T, n w) ≤ (D + c + s) * H := mul_le_mul_of_nonneg_left (by linarith) h42
  have h45 : 3 * H / A = H / A + 2 * H / A := by ring
  rw [h45]
  linarith

end ExplicitBounds2.NSDominates

end
