import Arithmetic.ExplicitBounds.SubspaceTheorem.SubmatrixDetEqGtSymm
import Arithmetic.ExplicitBounds.SubspaceTheorem.MulFactorialLeFactorial
import Arithmetic.ExplicitBounds.SubspaceTheorem.ImpFieldNumberImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.Lemmas3
section
noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2 _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem impLe8 : ImpLeImpImp4 := by
  intro x2 C₃ x3 hH hM hE hCB x4 x5 x6 n R d s u hn K _ _ hd L h₁ hL hh₁ T x7 x8 h6 a b x lam
    h8 h S₀ x9 hb hV k hk x10 x11 hG
  classical
  set X := oneAddLogAbsDiscr K h₁ + S₀ with hX
  set ImpEq : ℝ := (kappa37 x2 C₃ x3 n R d s u : ℝ) with h9
  set x12 := x2 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with x13
  have h10 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have h11 : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have h14 : 0 ≤ Real.log (prodMemAbsNorm T) := by
    apply Real.log_nonneg
    unfold prodMemAbsNorm
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h15 : 1 ≤ oneAddLogAbsDiscr K h₁ := by simp only [oneAddLogAbsDiscr]; linarith
  have h16 : h₁ ≤ X := by simp only [hX, oneAddLogAbsDiscr]; linarith
  have h17 : oneAddLogAbsDiscr K h₁ ≤ X := by simp only [hX]; linarith
  have h18 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have arg43 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h19 : (0 : ℝ) ≤ x3 n R d := Nat.cast_nonneg _
  have h20 : (0 : ℝ) ≤ x12 := Nat.cast_nonneg _
  have h22 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h24 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have x14 : ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + x12) ≤ ImpEq := by
    have hsum : (x12 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (x2 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (x2 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + x12)
        ≤ ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (x2 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = ImpEq := by
          simp only [h9, kappa37]
          push_cast
          ring
  have h25 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + x3 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h25 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have h26 : ((n.factorial : ℝ) + 1) * x12 ≤ ImpEq := by
    refine le_trans ?_ x14
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * x12 ≤ ((n.factorial : ℝ) + 1) * (1 + x12) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + x12)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have x15 : ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ ImpEq := by
    refine le_trans ?_ x14
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + x12) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + x3 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + x12)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have h27 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + x3 n R d + 1) ≤ ImpEq := by
    refine le_trans ?_ x14
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + x12) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have h28 : (1 : ℝ) ≤ 1 + x12 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + x3 n R d + 1)
        = (((C₃ n R d : ℝ) + x3 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + x3 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + x12)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have h29 : 1 ≤ ImpEq := le_trans hP2 x15
  have hGX : ImpEq * X ≤ h := hG
  have h30 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) h29) hGX
  have oneAddListHeight2_2 : 0 < h := by linarith
  have h33 : 0 < n := by omega
  have hmono : Monotone lam := h8.monotone11
  have hx0 := (h8.2 ⟨0, h33⟩).1
  have h34 := exp_sub_mul_factorial x4 hL hh₁ T x7 x8 h6.1 b (h + S₀) hb (x ⟨0, h33⟩) hx0.1
    (h8.1.ne_zero _)
  rw [← (h8.2 ⟨0, h33⟩).2.1, hd] at h34
  have h35 : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have h36 : 0 < lam ⟨0, h33⟩ := lt_of_lt_of_le h35 h34
  have h37 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le h36 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have h38 : 0 ≤ Real.log n.factorial := Real.log_nonneg h22
  have h39 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, h33⟩) := by
    have := Real.log_le_log h35 h34
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have h40 : ∀ i, Real.log (lam ⟨0, h33⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log h36 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set x16 := ∑ i, Real.log (lam i) with x17
  have hMk := hM n R d K hd L h₁ hL hh₁ T x7 x8 h6 a b x lam h8
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (h37 i).ne')] at hMk
  have h41 : (d : ℝ) * x16 + sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x7 x8) a b ≤ C₃ n R d * oneAddLogAbsDiscr K h₁ :=
    (abs_le.mp hMk).2
  have h42 : x16 ≤ R * h + S₀ + C₃ n R d * oneAddLogAbsDiscr K h₁ := by
    have h2 : (C₃ n R d : ℝ) * oneAddLogAbsDiscr K h₁ ≤ d * (C₃ n R d * oneAddLogAbsDiscr K h₁) :=
      le_mul_of_one_le_left (mul_nonneg arg43 (by linarith)) h10
    have : (d : ℝ) * x16 ≤ d * (R * h + S₀ + C₃ n R d * oneAddLogAbsDiscr K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h43 : k - 1 < n := by omega
  set field32 := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, h43⟩) with x18
  have h44 : Real.log (prodMemAbsNorm T) / d + h / ((s : ℝ) + 1) ≤ field32 := x11
  have h45 : h / ((s : ℝ) + 1) ≤ field32 := by linarith [div_nonneg h14 h11]
  have h46 : 0 ≤ field32 := le_trans (div_nonneg oneAddListHeight2_2.le (by positivity)) h45
  obtain ⟨g, π, x19, x20, x21⟩ := hE n R d K hd L h₁ hL hh₁ T x7 x8 h6 a b x lam h8
  have h47 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, h48, h49⟩ := x20 j
      exact ⟨t, h48, h49⟩
  have h50 := castLE_eq_castLE h47 k hk.le
  obtain ⟨ξ, y, x22, h51, x23, x24, x25⟩ :=
    x6 K n k hk g (linearIndependent2 h8.1 h47)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (x19 j).1 i
  have h52 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, tendstoAtTop, -, hyc⟩ := x25 c
    rw [hyc]
    exact isIntegral_det _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, h52 c i⟩
  have h53 : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have h54 : ∀ w, (eqGt9 L (x7 w)).det ≠ 0 := fun w => det_ne_zero3 (h6.1 w)
  have h55 : ∀ v ∈ T, (eqGt9 L (x8 v)).det ≠ 0 :=
    fun v fn94 => det_ne_zero3 (h6.2 v fn94)
  let s3 : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (fn207 n (n - k) I a)) = s3
  let rat : ℝ := lam ⟨k - 1, h43⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let field34 : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (x3 n R d * oneAddLogAbsDiscr K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (fn207 n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (fn207 n (n - k) I j))) * F w I)
  have h56 : 0 < rat := div_pos (h37 _) (h37 _)
  have h57 : rat ≤ 1 := (div_le_one (h37 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact h56
    · exact one_pos
  have h58 : ∀ w I, 0 < field34 w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (fn207 n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => h37 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (fn207 n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (injective5 n (n - k) I)
  have hwy : ∀ w I c, w ((submatrixDetDef (n - k) (eqGt9 L (x7 w)) *ᵥ y c) I) ≤ field34 w I := by
    intro w I c
    obtain ⟨J, tendstoAtTop, x26, hyc⟩ := x25 c
    rw [hyc, ← (hCB K n (n - k) (eqGt9 L (x7 w)) (eqGt9 L (x7 w))).2.2]
    have x27 := x4 K w.1 (n - k)
      (Matrix.of fun a b' => (eqGt9 L (x7 w) *ᵥ g (J.orderEmbOfFin tendstoAtTop b')) (fn207 n (n - k) I
          a))
      (fun a => Real.exp (b w (fn207 n (n - k) I a)))
      (fun a => lam ((π w).symm (fn207 n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin tendstoAtTop b'))
      (Real.exp (x3 n R d * oneAddLogAbsDiscr K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (h37 _).le)
      (fun _ => (h37 _).le) (fun a b' => by
        have h1 := x21 w ((π w).symm (fn207 n (n - k) I a)) (J.orderEmbOfFin tendstoAtTop b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have m2 : min (∏ a, lam ((π w).symm (fn207 n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin tendstoAtTop b')) ≤
        (∏ a, lam ((π w).symm (fn207 n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (fn207 n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (fn207 n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ s3, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (fn207 n (n - k) I a)) = s3 := hc
        have key := prod_fin_orderEmbOfFin_tendstoAt hkp x10 hp1 lam (fun i => (h37 i).le) hmono J tendstoAtTop
          x26
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (h37 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (fn44 (fun b' => eqGt9 L (x7 w) *ᵥ g (J.orderEmbOfFin tendstoAtTop b')) I)
        = w.1 (Matrix.of fun a b' =>
            (eqGt9 L (x7 w) *ᵥ g (J.orderEmbOfFin tendstoAtTop b')) (fn207 n (n - k) I a)).det := rfl
      _ ≤ _ := x27
      _ ≤ field34 w I := by
        simp only [field34]
        gcongr
  have h59 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos h56.le h57
    · simp
  have h60 : ∀ w I, Real.log (field34 w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁) + ∑ j, b w (fn207 n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (fn207 n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h61 : Real.exp (x3 n R d * oneAddLogAbsDiscr K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (fn207 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (fn207 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => h37 _).ne'
    simp only [field34]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf h61) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf h61) hP1, Real.log_mul hf h61, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (fn207 n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (fn207 n (n - k) I j)))
        (fun j _ => (h37 _).ne')]
    simp only [Real.log_exp]
    ring
  have h62 : ∀ w, ∑ I, Real.log (F w I) ≤ -field32 := fun w => by
    let S : Finset (Fin n) := s3.map (π w).toEmbedding
    have h63 : s3.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, h63]
    have hr : fn207 n (n - k) (equivFinOfCardEqCard_finset_lenCard_fin n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [fn207]
    have hc : cond w (equivFinOfCardEqCard_finset_lenCard_fin n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (fn207 n (n - k) (equivFinOfCardEqCard_finset_lenCard_fin n (n - k) ⟨S, hS⟩) a)) = s3
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => h59 w I
    have h2 : Real.log (F w I₀) = -field32 := by
      simp only [F, hI₀, ↓reduceIte, rat, x18]
      rw [← inv_div, Real.log_inv]
    linarith
  have h64 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (fn207 n (n - k) I j))) ≤
      x16 - k * Real.log (lam ⟨0, h33⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (fn207 n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (fn207 n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = x16 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, h33⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, h33⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, h33⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h40 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have h65 : ∀ w I, ∑ j, b w (fn207 n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (fn207 n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have h66 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h67 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have h68 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have h69 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ x3 n R d * oneAddLogAbsDiscr K h₁ := mul_nonneg h19 (by linarith)
  have h70 : (0 : ℝ) ≤ C₃ n R d * oneAddLogAbsDiscr K h₁ := mul_nonneg arg43 (by linarith)
  have x28 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (x3 n R d * oneAddLogAbsDiscr K h₁) +
      C₃ n R d * oneAddLogAbsDiscr K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg _)
    have h71 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have h72 : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have h73 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h68 (by linarith)
    have h74 : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right h73 hA) (mul_le_mul_of_nonneg_left h72 (by positivity))
    have eqGt5 := add_one_add_factorial n d (C₃ n R d) (x3 n R d) (by omega)
    have h75 : (n : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁) ≤ n * (x3 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h17 h19) (Nat.cast_nonneg _)
    have oneLemmaFintype : (C₃ n R d : ℝ) * oneAddLogAbsDiscr K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left h17 arg43
    have h76 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left h18 (by
        positivity)
    have h77 : (((n : ℝ) + 1) + n.factorial + n * x3 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ ImpEq * X :=
      mul_le_mul_of_nonneg_right (eqGt5.trans x15) (by linarith)
    linarith
  have h78 : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) oneAddListHeight2_2
  have h79 : ∀ w I, Real.log (field34 w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [h60]
    have e2 : ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁) ≤ n * (x3 n R d * oneAddLogAbsDiscr K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have h81 : (k : ℝ) * (-(Real.log (lam ⟨0, h33⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) h69
    linarith [h65 w I, h64 w I, h59 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with tendstoAtTop
  have h82 : J ≠ 0 := h78.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (field34 w I) / J
  have h83 : ∀ w I, Real.exp (c w I * J) = field34 w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ h82, Real.exp_log (h58 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one h78).mpr (h79 w I)
  have hper : ∀ w, ∑ I, Real.log (field34 w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * x16 - field32 := fun w => by
    rw [Finset.sum_congr rfl fun I _ => h60 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sum_fin_sum_fin_eq_sub_one hp1 (b w)
    have x29 : ∑ r, Real.log (lam ((π w).symm r)) = x16 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (fn207 n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * x16 := by
      rw [← x29]
      exact sum_fin_sum_fin_eq_sub_one hp1 fun r => Real.log (lam ((π w).symm r))
    have := h62 w
    linarith
  have x30 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (fn207 n (n - k) I j)
  have h84 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (absNormAsIdealDef v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (fn207 n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sum_fin_sum_fin_eq_sub_one hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, absNormAsIdealDef]
    rw [hs]
    ring
  have h85 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (field34 w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ h82]
  have x31 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (field34 w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * x16 - field32) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (field34 w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * x16 - field32) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, x30] at hsum
    linarith [hsum]
  have h86 : sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x7 x8) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (absNormAsIdealDef v) := rfl
  have h87 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁)) ≤ n.factorial * (1 + x3 n R d * oneAddLogAbsDiscr K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast mul_factorial_le_factorial (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have x29 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have h88 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have h89 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 h88) e1
    have h90 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left x29 h88) e1
    have h81 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁) ≤
        n.factorial * (x3 n R d * oneAddLogAbsDiscr K h₁) := mul_le_mul_of_nonneg_right h90 hCs
    linarith
  have h91 : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      mul_factorial_le_factorial (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have x29 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans x29
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * oneAddLogAbsDiscr K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * oneAddLogAbsDiscr K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + x3 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left h87 h11
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * oneAddLogAbsDiscr K h₁) ≤
          n.factorial * (C₃ n R d * oneAddLogAbsDiscr K h₁) := mul_le_mul_of_nonneg_right h91 h70
      have h92 : (n.factorial : ℝ) * (C₃ n R d * oneAddLogAbsDiscr K h₁) ≤
          d * (n.factorial * (C₃ n R d * oneAddLogAbsDiscr K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) h70) h10
      have h93 : 1 + x3 n R d * oneAddLogAbsDiscr K h₁ + C₃ n R d * oneAddLogAbsDiscr K h₁ ≤
          ((C₃ n R d : ℝ) + x3 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left h17 h19, mul_le_mul_of_nonneg_left h17 arg43]
      have h94 : (d : ℝ) * (n.factorial * (1 + x3 n R d * oneAddLogAbsDiscr K h₁ + C₃ n R d * oneAddLogAbsDiscr K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + x3 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h93 (by positivity)) h11
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + x3 n R d + 1) * X))) ≤
        d * (ImpEq * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h27 (by
          linarith : (0 : ℝ) ≤ X))
        h11
      linarith
    have x29 : (d : ℝ) * (ImpEq * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX h11
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have h95 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have x32 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (prodMemAbsNorm T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [h85, h84, h95]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [tendstoAtTop]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have h96 : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (x3 n R d * oneAddLogAbsDiscr K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * oneAddLogAbsDiscr K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ h96]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (prodMemAbsNorm T) ≤ d * field32 := by
      have e1 := mul_le_mul_of_nonneg_left h44 h11
      have e2 : (d : ℝ) * (Real.log (prodMemAbsNorm T) / d) = Real.log (prodMemAbsNorm T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have h97 : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have h98 := mul_le_mul_of_nonneg_left h41 hm0
    rw [h86] at h98
    linarith [x31, g1, g2, h97, h98]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - sumMemSum T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := sum_mem_sum_mul T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (sumFinMul (submatrixDetEqGtSymm L h53 (n - k)) (finFunctionFinEquiv (x8 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v fn94 I c'
    rw [sumFin_submatrixDet_finFunctionFinEquiv_eq hCB L h53 (n - k) (x8 v) (h55 v fn94)]
    obtain ⟨J, tendstoAtTop, -, hyc⟩ := x25 c'
    change v ((submatrixDetDef (n - k) (eqGt9 L (x8 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (eqGt9 L (x8 v)) (eqGt9 L (x8 v))).2.2]
    have x27 := x5 K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (eqGt9 L (x8 v) *ᵥ g (J.orderEmbOfFin tendstoAtTop b')) (fn207 n (n - k) I
          i))
      (fun i => absNormAsIdealDef v ^ (-(a v (fn207 n (n - k) I i) : ℤ)))
      (fun i b' => (x19 (J.orderEmbOfFin tendstoAtTop b')).2 v fn94 _)
    calc v (fn44 (fun b' => eqGt9 L (x8 v) *ᵥ g (J.orderEmbOfFin tendstoAtTop b')) I)
        = v.1 (Matrix.of fun i b' =>
            (eqGt9 L (x8 v) *ᵥ g (J.orderEmbOfFin tendstoAtTop b')) (fn207 n (n - k) I i)).det := rfl
      _ ≤ _ := x27
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [absNormAsIdealDef, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have x33 : (x2 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      oneAddLog (submatrixDetEqGtSymm L h53 (n - k)) ≤ J := by
    have h99 : (x2 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = x12 := by
      rw [Nat.choose_symm hk.le]
    rw [h99]
    have hB : maxOneISup (submatrixDetEqGtSymm L h53 (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      maxOne_submatrixDet_eq_gt hL hh₁ (n - k)
    have hB1 : 1 ≤ maxOneISup (submatrixDetEqGtSymm L h53 (n - k)) := le_max_left _ _
    have h100 : Real.log (maxOneISup (submatrixDetEqGtSymm L h53 (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) h16 hh₁ (Nat.cast_nonneg _)
    have h101 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have h102 : oneAddLog (submatrixDetEqGtSymm L h53 (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold oneAddLog
      have h71 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have h103 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right h101 (by linarith)
      have h104 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, oneAddLogAbsDiscr]
        linarith
      linarith
    calc (x12 : ℝ) * oneAddLog (submatrixDetEqGtSymm L h53 (n - k)) ≤ x12 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left h102 h20
      _ = 2 * (((n.factorial : ℝ) + 1) * x12) * X := by ring
      _ ≤ 2 * ImpEq * X := by
          have := mul_le_mul_of_nonneg_right h26 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [tendstoAtTop]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this oneAddListHeight2_2.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (le_sub hk
      x10)
    K hd (submatrixDetEqGtSymm L h53 (n - k)) (submatrixDet_det_ne_zero2 L h53 (n - k)) T
    (fun w => finFunctionFinEquiv (x7 w)) (fun v => finFunctionFinEquiv (x8 v)) y' x23 c a' J hc1
    (fun w I c' => by
      rw [h83, sumFin_submatrixDet_finFunctionFinEquiv_eq hCB L h53 (n - k) (x7 w) (h54 w)]
      exact hwy w I c')
    hfin hvol x33 ξ x22 x24
  rw [h51, h50] at hres
  exact hres
end ExplicitBounds2.SubspaceTheorem2
