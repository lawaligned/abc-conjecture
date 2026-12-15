import Arithmetic.ExplicitBounds.SubspaceTheorem.MulFactorialMul
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpFieldNumberFieldFinrank

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem relativeLogHeight2_eq_mulHeight2 {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeLogHeight2 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem affineHeight2_le_log_maxOne {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, sumFinMul B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (h6 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : affineHeight2 ξ ≤ Real.log (maxOneISup B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have x2 := one_le_maxOne2 B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have h8 : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact h8
  have h9 : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 h9 ⟨ξ, hmem ξ h6⟩
  have h10 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using h10)
  have h11 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h14 : ∀ w : InfinitePlace F, infiniteNorm2 w r ≤ maxOneISup B := fun w =>
    ciSup_le fun j => (le64 w _).trans (le_maxOne B f i j)
  have h15 : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm2 w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have h16 : ∀ v : FinitePlace F, finiteNorm2 v r ≤ 1 := fun v =>
    ciSup_le fun j => le_one3 v (B f i j)
  have h17 : ∀ v : FinitePlace F, 0 ≤ finiteNorm2 v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm2 w r ^ w.mult ≤ maxOneISup B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm2 w r ^ w.mult ≤ ∏ w : InfinitePlace F, maxOneISup B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h15 w) _)
            (fun w _ => pow_le_pow_left₀ (h15 w) (h14 w) _)
      _ = maxOneISup B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeLogHeight2 r ≤ maxOneISup B ^ Module.finrank ℚ F := by
    unfold relativeLogHeight2
    calc (∏ w : InfinitePlace F, infiniteNorm2 w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finiteNorm2 v r
        ≤ maxOneISup B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (prod_le_one2 h17 h16)
            (finprod_nonneg fun v => h17 v) (pow_nonneg (by linarith) _)
      _ = maxOneISup B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeLogHeight2 r := by
    rw [relativeLogHeight2_eq_mulHeight2 r hr0]
    exact Height.mulHeight_pos r
  rw [h10]
  unfold affineHeight2
  rw [relativeLogHeight2_eq_mulHeight2 _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← relativeLogHeight2_eq_mulHeight2 r hr0, div_le_iff₀ h11]
  calc Real.log (relativeLogHeight2 r) ≤ Real.log (maxOneISup B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (maxOneISup B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem sum_mem_sum_update_add_sum_eq {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (fn94 : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) fn94
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) fn94
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem sum_update_sub_one_add_one_eq {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem impLe5 : ImpLeImpImp2 := by
  classical
  intro x3 hR N q d t u hN K _ _ hd B hB T h8 h9 y hy c a J hc1 hw fn94 hvol tendstoAtTop x4 ξ hξ h6
  replace x4 := PLift.up x4
  have h10 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h11 : (1 : ℝ) ≤ d := by exact_mod_cast h10
  have h14 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have x2 := one_le_maxOne2 B
  have hℓ : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg x2
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have oneAddListHeight2_2 : 1 + Real.log (maxOneISup B) ≤ oneAddLog B := by unfold oneAddLog; linarith
  have x5 : ((x3 N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * oneAddLog
      B ≤ J := by
    have h := tendstoAtTop
    simp only [kappa30] at h
    push_cast at h
    linarith
  have h15 : (0 : ℝ) ≤ x3 N q d t u := Nat.cast_nonneg _
  have h16 : 0 ≤ oneAddLog B := by linarith
  have h17 : ((u : ℝ) + 1) * oneAddLog B ≤ J := by
    nlinarith [mul_nonneg h15 h16, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h16]
  have h18 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * oneAddLog B ≤ J := by
    nlinarith [mul_nonneg h15 h16, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h16]
  have h19 : (x3 N q d t u : ℝ) * oneAddLog B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h16,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h16]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have h20 : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ oneAddLog B) zero_le_one (by linarith)]
  by_cases h22 : ∃ f i, ∀ b, sumFinMul B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := h22
    have key := affineHeight2_le_log_maxOne hN B hB y hy f i hfi ξ hξ h6
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (maxOneISup B) ≤ oneAddLog B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at h22
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = mulFactorialMul N d (maxOneISup B) := ⟨_, rfl⟩
  have h24 : 1 ≤ Q := hQ ▸ one_le_mulFactorial (by omega) d x2
  have h25 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (mulFactorial_pow_le_exp hN h10 x2).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left oneAddListHeight2_2 (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (sumFinMul B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact sumFin_le_mulFactorial_maxOne B (h8 w) (hB (h8 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left h20.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le h24 (Real.one_le_exp h20.le)
  have h26 : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right h25 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have h27 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := h22 (h8 w) i
    obtain ⟨sigGenPtConstDep, hxo⟩ := eq_sumFin_eq_gt B (h8 w) i (y b)
    have h28 : sigGenPtConstDep ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have h29 : c w i * J ≤ 0 := by nlinarith
    have hwx : w (sigGenPtConstDep : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have h30 : w (sigGenPtConstDep : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 h29)
    have h1 := one_le_mul_pow sigGenPtConstDep h28 hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (h8 w) i b)
      w h30
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx h26 (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have h33 : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left h14 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) h20,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) h20.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - sumMemSum T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', h34, h35, h36⟩ := Nat.find_spec hex
  have h37 : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - sumMemSum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [h36]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have h38 : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → sumMemSum T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v h39 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have x6 : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_update_sub_one_add_one_eq _ hi
    have h40 : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (h34 _ _)
        · rw [Function.update_of_ne hj]
          exact h34 _ _
      · rw [Function.update_of_ne hx]
        exact h34 x j
    have h41 : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_mem_sum_update_add_sum_eq T (fun _ n => n) a' h39 r
      rw [← ha''] at h
      omega
    have h42 : sumMemSum T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        sumMemSum T a' := by
      have h := sum_mem_sum_update_add_sum_eq T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' h39 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold sumMemSum
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - sumMemSum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := h37 a'' h40 hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have h43 : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have h44 : sumMemSum T' a' = sumMemSum T a' := by
    rw [hT']
    unfold sumMemSum
    refine Finset.sum_filter_of_ne fun v _ fn94 => ?_
    by_contra h
    push_neg at h
    apply fn94
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have h45 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have h46 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨h39, h2⟩ := (h43 v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := h22 (h9 v) i
    obtain ⟨sigGenPtConstDep, hxo⟩ := eq_sumFin_eq_gt B (h9 v) i (y b)
    have h28 : sigGenPtConstDep ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have h47 : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [h45 v]
    have hai : a v i ≠ 0 := by have := h34 v i; omega
    have hvx : v (sigGenPtConstDep : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (fn94 v h39 i b).trans (inv_anti₀ h47 (le_self_pow₀ (h45 v) hai))
    have h1 := one_le_pow_mul sigGenPtConstDep h28 hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (h9 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul h26 hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 h47.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ h47.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp h47).2 h4
  have h48 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : sumMemSumMulLog T' a' ≤ 6 * (d : ℝ) * N * J := by
    have h49 : sumMemSumMulLog T' a' ≤ 2 * sumMemSum T' a' := by
      unfold sumMemSumMulLog sumMemSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v fn94 => ?_
      have h2 := ((h43 v).1 fn94).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have h50 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases h51 : T'.Nonempty
    · obtain ⟨v, fn94⟩ := h51
      obtain ⟨h39, h2⟩ := (h43 v).1 fn94
      have hk := h38 v h39 h2
      have x7 := h46 v fn94
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) h20.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have h29 := mul_le_mul_of_nonneg_right h48 h20.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left h14
              (mul_nonneg (Nat.cast_nonneg _) h20.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right h11 h20.le
      have h52 : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) h20.le
      rw [h44] at h49
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h51
      rw [h51]
      simp only [sumMemSumMulLog, Finset.sum_empty]
      exact mul_nonneg (by positivity) h20.le
  have hv' : ∀ v ∈ T', ∀ i b, v (sumFinMul B (h9 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have h39 := ((h43 v).1 hvm).1
    exact (fn94 v h39 i b).trans
      (inv_anti₀ (pow_pos (by linarith [h45 v]) _) (pow_le_pow_right₀ (h45 v) (h34 v i)))
  have h53 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - sumMemSum T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [h44]; exact h35
  have hsub : Real.log (prodMemAbsNorm T') ≤ Real.log (prodMemAbsNorm T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (prodMemAbsNorm S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (h45 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v fn94 => ((h43 v).1 fn94).1) fun v _ _ =>
        Real.log_nonneg (h45 v)
  exact hR N q d t u hN K hd B hB T' h8 h9 y hy c a' J hc1 h27 h22
    (fun v fn94 => ((h43 v).1 fn94).2) h46 horder hw hv' h53 h19
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) x4.down) ξ hξ h6

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
