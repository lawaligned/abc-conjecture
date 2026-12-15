import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private lemma zero_eq_zero2 {K : Type} [Field K] [NumberField K] : AbcStatement2.ht (0 : K) = 0 := by
  simp [AbcStatement2.ht, Height.logHeight₁_zero]

private lemma sub_one_eq_zero {K : Type} [Field K] [NumberField K] : AbcStatement2.ht (-1 : K) = 0 := by
  simp [AbcStatement2.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma zero_le12 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement2.ht x := by
  unfold AbcStatement2.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma le129 {K : Type} [Field K] [NumberField K] (n : ℕ) :
    AbcStatement2.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold AbcStatement2.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma mul_zero_fin_pow {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    hP3 (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, hP3,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using le129 (K := K) l

private lemma mul_pow_add_le (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma add_le_mul_field (x field71 : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ field71) :
    x + 2 ≤ x * field71 + 2 ∧ 4 ≤ x * field71 + 2 := by
  have : 0 ≤ x * (field71 - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma pow_add_pow_le_pow_add (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma pow_mul_add_one_add_one_le (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma mul_pow_add_pow_le_pow (x X : ℝ) (hx : 2 ≤ x) (h6 : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (mul_pow_add_le x hx).trans (pow_le_pow_left₀ (by linarith) h6 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma add_pow_add_one (x X : ℝ) (hx : 2 ≤ x) (h6 : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) h6 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma add_zero_add_zero (x field71 h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ field71) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * field71 + 2) ^ 14 * (h + 1) + 1) + (x * field71 + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * field71 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h6, h8⟩ := add_le_mul_field x field71 hx hd
  generalize x * field71 + 2 = X at h6 h8 hg' ⊢
  have h9 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (add_pow_add_one x X hx h6) (pow_mul_add_one_add_one_le X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (mul_pow_add_pow_le_pow x X hx h6) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) h9
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := pow_add_pow_le_pow_add X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma add_pow_mul_add_one_le_mul (x field71 h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ field71) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * field71 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h6, h8⟩ := add_le_mul_field x field71 hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) h6 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma add_pow_mul_add_one_add_le (x field71 h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ field71) (hh : 0 ≤ h) (h10 : 0 ≤ t)
    (ht : t ≤ (x * field71 + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * field71 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h6, h8⟩ := add_le_mul_field x field71 hx hd
  generalize x * field71 + 2 = X at h6 h8 ht ⊢
  have hΛ := pow_mul_add_one_add_one_le X h (by linarith) hh
  have h9 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have h11 : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have h14 : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) h6 6
  have h1 := mul_le_mul h14 hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem predImp20 : PredImpFieldNumber := by
  intro x2 hU x3 hCF x4 x5 δ K _ _ i G H x6 x7 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, x8, hg2, x9, x10⟩ := x2 δ K i G H x6 x7 hH
  obtain ⟨A, hA, x11⟩ := x3 K δ _ M i Ω C y hgen
  have i1 : C.IsIntegralAdjoinAlgebraicNumbers2 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y A /
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := x11
  set f : 𝓞 K →+* AlgebraicNumbers2 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set x12 : AlgebraicNumbers2[X] := M.Δ.map f with x13
  have h10 : x12 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset AlgebraicNumbers2 := x12.roots.toFinset with hS
  have h11 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e x14 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen x14 he).1
    simp only [value2, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h10, IsRoot.def, x13, eval_map]
    exact h0
  have h14 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h15 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' x12).trans
        ((natDegree_map_le (f := f)).trans h14))
  obtain ⟨h16, l, hl, hnorm⟩ := x4 Ω C g _ S hg2 x9 x8 i1 h11
  have h17 : C.finrankAlgebraicNumbers2Def ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h16.trans h17
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.finrankAlgebraicNumbers2Def := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul h15 h17
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', h18, h19, x15, x16⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm i1.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at h18
  have h20 : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have x17 := x5 K i Ω C _ (28 * δ ^ 9) l G' h20 h16 h18 i1.2.1 x15 hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have h22 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h24 : 0 ≤ H := (zero_le12 _).trans (hH 0)
  refine ⟨C.finrankAlgebraicNumbers2Def, h17, G', 0, -1, _, x17, ?_, ?_⟩
  · rw [zero_eq_zero2, sub_one_eq_zero]
    have hp := mul_zero_fin_pow (K := K) l (28 * δ ^ 9 - 1)
    have h25 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h19
    exact add_zero_add_zero δ (finrank ℚ K) H _ _ hx2 h22 h24 h19 (hp.trans h25)
  · intro P hP j
    rcases x10 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (add_pow_mul_add_one_le_mul _ _ _ hx2 h22 h24))
    · rcases x16 t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (add_pow_mul_add_one_add_le _ _ _ _ hx2 h22 h24 (zero_le12 t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end ExplicitBounds2.NSOneAlgebraMap
