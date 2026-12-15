import Arithmetic.ExplicitBounds.SubspaceTheorem.ProdMemFilterEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.NeZeroLogPlus

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2

def prodMemFilter {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (f3 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
             Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => f3 v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem one_sub_one_div {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem logMax_prod_mem_le_sum_mem_logMax {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    NSFactPrimeField.logMaxOne (∏ i ∈ s, x i) ≤ ∑ i ∈ s, NSFactPrimeField.logMaxOne (x i) := by
  refine (logMax_le_log _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem mul_add_mul_mulAdd (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * mulAddSubMulAdd N q t + 1 ≤ mulKappa11Mul N q d t ∧ 3 + 6 * N * mulAddOne8 N q t * d ≤ mulKappa11Mul N q d t := by
  have hr : 0 < mulAddOne8 N q t := by unfold mulAddOne8; positivity
  have hl : 1 ≤ kappa9 N q t := by
    show 0 < _
    unfold kappa9
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold kappa8; omega))
        (by omega)
  have h4 : 2 ≤ mulDefMulMul N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : kappa9MulMulAdd N q t = kappa9 N q t * N * mulAddOne8 N q t := rfl
  have hw : kappa9MulMulAdd N q t * mulDefMulMul N q t * (8 * d * N + 8) + 4 * N + 4 ≤ mulKappa11Mul N q d t := by
    unfold mulKappa11Mul; omega
  constructor
  · have hG : 2 * mulAddSubMulAdd N q t ≤ kappa9MulMulAdd N q t :=
      calc _ ≤ N * (mulAddOne8 N q t * kappa9 N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * mulAddSubMulAdd N q t ≤ kappa9MulMulAdd N q t * mulDefMulMul N q t * (8 * d * N + 8) :=
      calc _ = 2 * mulAddSubMulAdd N q t * (3 * N * (d + 2)) := by ring
        _ ≤ kappa9MulMulAdd N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * mulAddOne8 N q t * d ≤ N * mulAddOne8 N q t * (8 * d * N) := by
      have h0 : 6 * (N * mulAddOne8 N q t * d) ≤ (8 * N) * (N * mulAddOne8 N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * mulAddOne8 N q t * d = 6 * (N * mulAddOne8 N q t * d) := by ring
        _ ≤ (8 * N) * (N * mulAddOne8 N q t * d) := h0
        _ = N * mulAddOne8 N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * mulAddOne8 N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ kappa9 N q t * mulDefMulMul N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * mulAddOne8 N q t * d ≤ kappa9MulMulAdd N q t * mulDefMulMul N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * mulAddOne8 N q t * d ≤ N * mulAddOne8 N q t * (8 * d * N) + N * mulAddOne8 N q t * 8 := by omega
        _ = N * mulAddOne8 N q t * (8 * d * N + 8) := by ring
        _ ≤ (kappa9 N q t * mulDefMulMul N q t) * (N * mulAddOne8 N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = kappa9MulMulAdd N q t * mulDefMulMul N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem leImp_kappa26_2 (f4 : FieldNumberFieldFinrank3) : LeImpField10 kappa26 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T f3 y _hy a J x2 x3 x4 h6 x5 x6 tendstoAtTop x7
  replace x7 := PLift.up x7
  have hN1 : 1 ≤ N := by omega
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h8
  have h9 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = mulDefMulMul N q t := by simp [mulDefMulMul]
  obtain ⟨v₀⟩ := nonempty_finitePlace (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (f3 v₀).elim0)
  have h10 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h10 v).le
  have h11 : ∀ g, (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => f3 v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / mulAddOne8 N q t) := by
    intro g
    simp only [prodMemFilter, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h14 : ∀ g, (0 : ℝ) < Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) := by
    intro g
    rw [h11]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h10 v]) _
  have h15 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) := by exact_mod_cast h14 g
    exact_mod_cast h
  have h16 : ∀ g, prodMemFilter (mulAddOne8 N q t) T f3 a g ≠ ⊥ := by
    intro g h
    have h1 := h14 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h17 : ∀ g, Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) =
      ∑ v ∈ T.filter (fun v => f3 v = g.1),
      ((a v g.2 / mulAddOne8 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h11, Real.log_prod (fun v _ => (pow_pos (by linarith [h10 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have x8 : ∑ g, Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) = ∑ v ∈ T,
      ((∑ i, a v i / mulAddOne8 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [h17, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T f3 fun v =>
      ((a v i / mulAddOne8 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have x9 : ∑ g, Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) ≤ 6 * (d : ℝ) * N * J :=
    x8.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) h6)
  have h18 : ∀ g, Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (h15 g')) (Finset.mem_univ g)).trans x9
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h19 : 1 ≤ maxOneISup B := le_max_left _ _
  have h20 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg h19
  have hH : oneAddLog B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxOneISup B) := rfl
  have h22 : 1 ≤ oneAddLog B := by rw [hH]; linarith
  have hS0 : 0 ≤ kappa3MulOne F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h24 : kappa3MulOne F d ≤ kappa3 d * oneAddLog B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have h25 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) tendstoAtTop
  have h26 : ∀ X Y : ℕ, X ≤ 2 + mulDefMulMul N q t * d + (d + 2) * kappa9MulMulAdd N q t * mulDefMulMul N q t +
      kappa9MulMulAdd N q t * mulDefMulMul N q t * d + mulDefMulMul N q t + mulAddOne8 N q t * mulDefMulMul N q t * d + mulAddOne8 N q t * d →
      Y ≤ N + 1 → kappa3 d * X + Y ≤ kappa26 N q d t u := by
    intro X Y hX hY
    unfold kappa26
    have := Nat.mul_le_mul_left (kappa3 d) hX
    omega
  have h27 : ∀ X Y : ℕ, kappa3 d * X + Y ≤ kappa26 N q d t u →
      (X : ℝ) * kappa3MulOne F d + Y * oneAddLog B ≤ (kappa26 N q d t u : ℝ) * oneAddLog B := by
    intro X Y h
    have h1 : ((kappa3 d * X + Y : ℕ) : ℝ) * oneAddLog B ≤ (kappa26 N q d t u : ℝ) * oneAddLog B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * kappa3MulOne F d ≤ X * (kappa3 d * oneAddLog B) :=
        mul_le_mul_of_nonneg_left h24 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h28 : kappa3MulOne F d ≤ J := by
    have h := h27 1 0 (h26 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ prodMemFilter (mulAddOne8 N q t) T f3 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (kappa3MulOne F d) * (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => fieldNumber21 d F hd (prodMemFilter (mulAddOne8 N q t) T f3 a g) (h16 g)
  choose eq62 x10 h29 h30 using hsg
  have h33 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {eq62 g} = prodMemFilter (mulAddOne8 N q t) T f3 a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (prodMemFilter (mulAddOne8 N q t) T f3 a g)).mpr
        (x10 g))
  choose m hm using h33
  have h34 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact h29 g h1
  have h35 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => h34 g (Ideal.absNorm_eq_zero_iff.mp h)
  have h36 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast h35 g
  obtain ⟨M, h37⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h38 : 0 < M := by
    rw [h37]
    exact Finset.prod_pos fun g _ => by exact_mod_cast h35 g
  have h39 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h39 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h37]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (eq62 g) : ℝ)| =
      (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (eq62 g)).natAbs : ℝ) = |(Algebra.norm ℤ (eq62 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h40 : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ kappa3MulOne F d + Real.log
      (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (kappa3MulOne F d) * (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (h15 g) (by positivity))
    refine (logMax_le_log (eq62 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h30 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h14 g) _).ne', Real.log_exp,
        Real.log_rpow (h14 g)]
      ring
  have h41 : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ kappa3MulOne F d + 6 * N * J := by
    intro g
    have h1 := h40 g
    have h2 : Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h18 g]
    linarith
  have x11 : ∑ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ mulDefMulMul N q t * kappa3MulOne F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [x9]
    calc ∑ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ ∑ g, (kappa3MulOne F d + Real.log
          (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) / d) :=
          Finset.sum_le_sum fun g _ => h40 g
      _ = mulDefMulMul N q t * kappa3MulOne F d + (∑ g, Real.log
          (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h42 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * kappa3MulOne F d := by
    intro g
    have h1 := (fieldNumber34 d F hd (eq62 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (eq62 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (h14 g) (by linarith [h36 g])
    have h2 : Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| ≤ Arithmetic2.logPlus (Algebra.norm ℤ (eq62 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (h14 g).ne' (by linarith [h36 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h40 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (kappa3MulOne F d + Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) / d) =
        d * kappa3MulOne F d + Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) := by
      field_simp
    linarith
  have h43 : Real.log (M : ℝ) ≤ mulDefMulMul N q t * d * kappa3MulOne F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h37, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h35 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * kappa3MulOne F d :=
          Finset.sum_le_sum fun g _ => h42 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h44 : Arithmetic2.logPlus M = Real.log M := by
    unfold Arithmetic2.logPlus
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ mulAddOne8 N q t * ∑ j, B g i j * y b j = eq62 (g, i) ^ mulAddOne8 N q t * z := by
    intro g i b
    have h45 : prodMemFilter (mulAddOne8 N q t) T f3 a (g, i) ^ mulAddOne8 N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold prodMemFilter
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ x12
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          x12 ((FinitePlace.maximalIdeal_inj v v').mp
                  (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v fn94
        obtain ⟨x13, x14⟩ := Finset.mem_filter.mp fn94
        apply asIdeal_pow_dvd_span
        have hf : f3 v = g := x14
        have h1 := x5 v x13 i b
        rw [hf] at h1
        have h46 : sumFinMul B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [sumFinMul, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h46] at h1
        have h47 : a v i / mulAddOne8 N q t * mulAddOne8 N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h10 v]) _)
            (pow_le_pow_right₀ (h10 v).le h47))
    have h48 : m (g, i) ^ mulAddOne8 N q t ∣ Ideal.span {(M : 𝓞 F) ^ mulAddOne8 N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have h49 : Ideal.span {eq62 (g, i) ^ mulAddOne8 N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ mulAddOne8 N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (prodMemFilter (mulAddOne8 N q t) T f3 a (g, i) ^ _)]
      exact mul_dvd_mul h48 h45
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp h49
  choose x15 x16 using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ kappa9MulMulAdd N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, eq62 (f', i) ^ mulAddSubMulAdd N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨f3 v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => eq62 (f', i) ^ mulAddSubMulAdd N q t)]
    generalize hs : Finset.univ.erase (f3 v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, prodMemFilter (mulAddOne8 N q t) T f3 a g ^ mulAddSubMulAdd N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have fn94 := mem12 v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp fn94).2.symm
    obtain ⟨z, x17, x18⟩ := SetLike.not_le_iff_exists.mp hnot
    apply le57 v z _ _ x18
    have e1 : ∀ g, Ideal.span {eq62 g ^ mulAddSubMulAdd N q t} =
        prodMemFilter (mulAddOne8 N q t) T f3 a g ^ mulAddSubMulAdd N q t * m g ^ mulAddSubMulAdd N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have h49 : Ideal.span {∏ g ∈ s, eq62 g ^ mulAddSubMulAdd N q t} ∣
        (∏ g ∈ s, prodMemFilter (mulAddOne8 N q t) T f3 a g ^ mulAddSubMulAdd N q t) * Ideal.span
            {((M ^ kappa9MulMulAdd N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ mulAddSubMulAdd N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ kappa9MulMulAdd N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (h39 g) _).trans (pow_dvd_pow _ (mulAdd_le_kappaMul q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ kappa9MulMulAdd N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ kappa9MulMulAdd N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h37]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp h49 (Ideal.mul_mem_mul x17 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, x19, x20⟩ := f4 d F hd (Fin q) (fun f => ∏ i, eq62 (f, i) ^ mulAddSubMulAdd N q t)
      (M ^ kappa9MulMulAdd N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h29 _))
        (pow_ne_zero _ h38.ne') hW
  have h50 : ∀ g, 0 ≤ NSFactPrimeField.logMaxOne (eq62 g) := fun g => zero_le_logMax (eq62 g)
  have hwb := mul_add_mul_mulAdd N q d t hN hq h8
  have h51 : Arithmetic2.logPlus M ≤ (kappa26 N q d t u : ℝ) * oneAddLog B := by
    have h := h27 (mulDefMulMul N q t * d) 0 (h26 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h44]
    linarith
  have h52 : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h41 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) h25) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h25
    linarith
  have h53 : ∀ g, NSFactPrimeField.logMaxOne (A g) ≤ mulKappa11Mul N q d t * J := by
    intro g
    have h1 := x20 g
    have hV : ∑ f, NSFactPrimeField.logMaxOne (∏ i, eq62 (f, i) ^ mulAddSubMulAdd N q t) ≤
        kappa9MulMulAdd N q t * (mulDefMulMul N q t * kappa3MulOne F d) + mulAddSubMulAdd N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (mulAddSubMulAdd N q t : ℝ) * NSFactPrimeField.logMaxOne (eq62 (f, i)) := Finset.sum_le_sum fun f _ =>
            (logMax_prod_mem_le_sum_mem_logMax _ _).trans (Finset.sum_le_sum fun i _ => logMax_pow_le_mul _ _)
        _ = mulAddSubMulAdd N q t * ∑ g', NSFactPrimeField.logMaxOne (eq62 g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ mulAddSubMulAdd N q t * (mulDefMulMul N q t * kappa3MulOne F d) + mulAddSubMulAdd N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left x11 (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mulAdd_le_kappaMul q t hN1))
            (by positivity)) le_rfl
    have x21 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ mulDefMulMul N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : Arithmetic2.logPlus (M ^ kappa9MulMulAdd N q t) ≤ kappa9MulMulAdd N q t * (mulDefMulMul N q t * d * kappa3MulOne F d) := by
      have h54 : (1 : ℝ) ≤ ((M ^ kappa9MulMulAdd N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold Arithmetic2.logPlus
      rw [abs_of_pos (by linarith), max_eq_right h54]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h27 ((d + 2) * kappa9MulMulAdd N q t * mulDefMulMul N q t + kappa9MulMulAdd N q t * mulDefMulMul N q t * d + mulDefMulMul N q
        t + 1) 0
      (h26 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * mulAddSubMulAdd N q t + 1 : ℕ) : ℝ) * J ≤ mulKappa11Mul N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h25
    push_cast at h5
    linarith
  have h55 : ∀ g i b, NSFactPrimeField.logMaxOne (x15 g i b) ≤ mulKappa11Mul N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (x6 b' j))
    have h56 : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ maxOneISup B := fun j => by
      unfold maxOneISup
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have h57 : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h56 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 (g, i)))) with hc0
    have h58 : 0 < c0 := Real.exp_pos _
    have x22 := (fieldNumber34 d F hd (eq62 (g, i))).2 (h29 (g, i))
    set Q := (M : ℝ) ^ mulAddOne8 N q t * (N * (maxOneISup B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (mulAddOne8 N q t * (((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 (g, i)))) with hE
    have h59 : c0 ^ mulAddOne8 N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h60 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le h19 e1
      have h61 : (1 : ℝ) ≤ N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) h61
    have h62 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (h50 (g, i))))
    have h63 : ∀ φ : F →+* ℂ, ‖φ ((x15 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((eq62 (g, i) : 𝓞 F) : F)‖ := by
        have h := x22 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((eq62 (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (h29 (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((eq62 (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h64 : ((M : ℤ) : F) ^ mulAddOne8 N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((eq62 (g, i) : 𝓞 F) : F) ^ mulAddOne8 N q t * ((x15 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (x16 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h64
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ mulAddOne8 N q t ≤ ‖φ ((eq62 (g, i) : 𝓞 F) : F)‖ ^ mulAddOne8 N q t :=
        pow_le_pow_left₀ h58.le hw _
      have h65 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h65] at hn
      have x23 := norm_nonneg (φ ((x15 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((x15 g i b : 𝓞 F) : F)‖ * c0 ^ mulAddOne8 N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((x15 g i b : 𝓞 F) : F)‖ * c0 ^ mulAddOne8 N q t ≤
              ‖φ ((x15 g i b : 𝓞 F) : F)‖ * ‖φ ((eq62 (g, i) : 𝓞 F) : F)‖ ^ mulAddOne8 N q t :=
              mul_le_mul_of_nonneg_left hce x23
          _ = (M : ℝ) ^ mulAddOne8 N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h57) (pow_nonneg (by linarith) _)
      calc ‖φ ((x15 g i b : 𝓞 F) : F)‖ = ‖φ ((x15 g i b : 𝓞 F) : F)‖ * (c0 ^ mulAddOne8 N q t * E) := by
            rw [h59, mul_one]
        _ = (‖φ ((x15 g i b : 𝓞 F) : F)‖ * c0 ^ mulAddOne8 N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have h66 := logMax_le_log (x15 g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le h60 h62) h63
    have h67 : Real.log (Q * E) = mulAddOne8 N q t * Real.log M + (Real.log N + (Real.log (maxOneISup B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + mulAddOne8 N q t * (((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ mulAddOne8 N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have h68 : (0 : ℝ) < N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h68).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' h68.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h67] at h66
    have h69 : (mulAddOne8 N q t : ℝ) * Real.log M ≤ mulAddOne8 N q t * (mulDefMulMul N q t * d * kappa3MulOne F d) :=
      mul_le_mul_of_nonneg_left h43 (Nat.cast_nonneg _)
    have h70 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h71 : Real.log (maxOneISup B) ≤ oneAddLog B := by rw [hH]; linarith
    have field103 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have x24 := mul_le_mul_of_nonneg_right field103 h25
    have h72 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have h73 : ((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 (g, i)) ≤ d * (kappa3MulOne F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h41 (g, i)) (h50 (g, i)) (by positivity)
    have x25 := mul_le_mul_of_nonneg_left h73 (Nat.cast_nonneg (mulAddOne8 N q t))
    have h74 : (N : ℝ) ≤ N * oneAddLog B := le_mul_of_one_le_right (by positivity) h22
    have h4 := h27 (mulAddOne8 N q t * mulDefMulMul N q t * d + mulAddOne8 N q t * d) (N + 1)
        (h26 _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * mulAddOne8 N q t * d : ℕ) : ℝ) * J ≤ mulKappa11Mul N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h25
    push_cast at h5
    linarith

  have x26 : (kappa9 N q t : ℝ) * sumMemSum T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8 N q * J ≤ ∑ g, (mulAddSubMulAdd N q t : ℝ) * Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have hT : Real.log (prodMemAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (h10 v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * sumMemSumMulLog T a - N * mulAddOne8 N q t * Real.log (prodMemAbsNorm T) ≤
        ((mulAddOne8 N q t - mulAddPowMul N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) := by
      rw [x8, hT, sumMemSumMulLog, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        one_sub_one_div (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold mulAddOne8; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : sumMemSum T a ≤ sumMemSumMulLog T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * sumMemSumMulLog T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * mulAddOne8 N q t * Real.log (prodMemAbsNorm T) ≤ d * J / (8 * (t + 1)) := by
      have h := x7.down
      simp only [mulMulAddMul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left h25 hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (prodMemFilter (mulAddOne8 N q t) T f3 a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (h14 g) (le_mul_of_one_le_right (h14 g).le (h36 g))
    calc _ ≤ kappa9 N q t * (sumMemSum T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ kappa9 N q t * (((mulAddOne8 N q t - mulAddPowMul N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, mulAddSubMulAdd, Nat.cast_mul]; ring
  refine ⟨eq62, fun x => x15 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { neZero7 := h38.ne'
      logPlusLe2 := h51
      neZero := h29
      powMulSumMul := fun g i b => x16 g i b
      sumMulProdMemErase := by
        have h := x19
        push_cast at h
        exact h
      logMaxLeMulAddMul := h52
      logMaxLeMul2 := fun x => h55 x.1 x.2.1 x.2.2
      logMaxLeMul5 := h53
      mul2 := x26 }

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
