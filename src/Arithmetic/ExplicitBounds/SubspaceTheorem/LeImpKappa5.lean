import Arithmetic.ExplicitBounds.SubspaceTheorem.ProdMemFilterEqGt
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2

theorem leImp_kappa26 (f3 : FieldNumberFieldFinrank3) (hTS : FintypeImpFinImpDimOf) : LeImpField9 kappa26 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T h6 y _hy a J x2 x3 x4 x5 x6 x7 tendstoAtTop
  have hN1 : 1 ≤ N := by omega
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h8
  have h9 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h10 : 2 ≤ kappa4 N t := le_kappa4 hN1
  obtain ⟨v₀⟩ := nonempty_finitePlace (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (h6 v₀).elim0)
  have h11 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h11 v).le
  have h14 : ∀ g, (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => eqGtDivSup N q t hN1 h6 a v = g), (Ideal.absNorm
          v.maximalIdeal.asIdeal : ℝ) ^ supLePow (kappa4 N t) (a v) := by
    intro g
    simp only [prodMemFilterEqGt, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h15 : ∀ g, (0 : ℝ) < Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g) := by
    intro g
    rw [h14]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h11 v]) _
  have h16 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g) := by exact_mod_cast h15 g
    exact_mod_cast h
  have h17 : ∀ g, prodMemFilterEqGt N q t hN1 T h6 a g ≠ ⊥ := by
    intro g h
    have h1 := h15 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h18 : ∀ g, Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) = ∑ v ∈ T.filter (fun
      v => eqGtDivSup N q t hN1 h6 a v = g),
      (supLePow (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h14, Real.log_prod (fun v _ => (pow_pos (by linarith [h11 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h19 : ∀ v ∈ T, (supLePow (kappa4 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v fn94 => by
    have h2 := x3 v fn94
    exact_mod_cast (finImp10 N (kappa4 N t) (a v) h10).2.2.2 (by omega)
  have x8 : ∑ g, Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) ≤ 6 * (d :
      ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) = ∑ v ∈ T,
          (supLePow (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [h18]
          exact Finset.sum_fiberwise T (eqGtDivSup N q t hN1 h6 a) _
      _ ≤ sumMemSumMulLog T a := Finset.sum_le_sum fun v fn94 => mul_le_mul_of_nonneg_right (h19 v fn94) (hlg
          v)
      _ ≤ _ := x5
  have h20 : ∀ g, Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) ≤ 6 * (d :
      ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (h16 g')) (Finset.mem_univ g)).trans x8
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h22 : 1 ≤ maxOneISup B := le_max_left _ _
  have h24 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg h22
  have hH : oneAddLog B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxOneISup B) := rfl
  have h25 : 1 ≤ oneAddLog B := by rw [hH]; linarith
  have hS0 : 0 ≤ kappa3MulOne F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h26 : kappa3MulOne F d ≤ kappa3 d * oneAddLog B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have h27 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) tendstoAtTop
  have h28 : ∀ X Y : ℕ, X ≤ 2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t +
      kappa15 N q t * kappa20 N q t * d + kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d →
      Y ≤ N + 1 → kappa3 d * X + Y ≤ kappa26 N q d t u := by
    intro X Y hX hY
    unfold kappa26
    have := Nat.mul_le_mul_left (kappa3 d) hX
    omega
  have h29 : ∀ X Y : ℕ, kappa3 d * X + Y ≤ kappa26 N q d t u →
      (X : ℝ) * kappa3MulOne F d + Y * oneAddLog B ≤ (kappa26 N q d t u : ℝ) * oneAddLog B := by
    intro X Y h
    have h1 : ((kappa3 d * X + Y : ℕ) : ℝ) * oneAddLog B ≤ (kappa26 N q d t u : ℝ) * oneAddLog B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * kappa3MulOne F d ≤ X * (kappa3 d * oneAddLog B) := mul_le_mul_of_nonneg_left h26
        (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h30 : kappa3MulOne F d ≤ J := by
    have h := h29 1 0 (h28 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ prodMemFilterEqGt N q t hN1 T h6 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (kappa3MulOne F d) * (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g) : ℝ) ^ ((1
          : ℝ) / d) :=
    fun g => fieldNumber21 d F hd (prodMemFilterEqGt N q t hN1 T h6 a g) (h17 g)
  choose eq62 x9 h33 h34 using hsg
  have h35 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {eq62 g} = prodMemFilterEqGt N q t hN1 T h6 a g * m := fun
      g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (prodMemFilterEqGt N q t hN1 T h6 a g)).mpr
        (x9 g))
  choose m hm using h35
  have h36 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact h33 g h1
  have h37 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => h36 g (Ideal.absNorm_eq_zero_iff.mp h)
  have h38 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast h37 g
  obtain ⟨M, h39⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h40 : 0 < M := by
    rw [h39]
    exact Finset.prod_pos fun g _ => by exact_mod_cast h37 g
  have h41 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by
        simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h41 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h39]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (eq62 g) : ℝ)| = (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)
      : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (eq62 g)).natAbs : ℝ) = |(Algebra.norm ℤ (eq62 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h42 : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ kappa3MulOne F d + Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a
      g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (kappa3MulOne F d) * (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g) : ℝ) ^ ((1
        : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (h16 g) (by
          positivity))
    refine (logMax_le_log (eq62 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h34 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h15 g) _).ne', Real.log_exp,
        Real.log_rpow (h15 g)]
      ring
  have h43 : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ kappa3MulOne F d + 6 * N * J := by
    intro g
    have h1 := h42 g
    have h2 : Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h20 g]
    linarith
  have x10 : ∑ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ kappa20 N q t * kappa3MulOne F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [x8]
    calc ∑ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ ∑ g, (kappa3MulOne F d + Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a
           g)) / d) :=
          Finset.sum_le_sum fun g _ => h42 g
      _ = kappa20 N q t * kappa3MulOne F d + (∑ g, Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a
          g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_finImp_kappa5_eq,
              Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h44 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * kappa3MulOne F d := by
    intro g
    have h1 := (fieldNumber34 d F hd (eq62 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (eq62 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (h15 g) (by linarith [h38 g])
    have h2 : Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| ≤ Arithmetic2.logPlus (Algebra.norm ℤ (eq62 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (h15 g).ne' (by linarith [h38 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h42 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (kappa3MulOne F d + Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) / d) =
        d * kappa3MulOne F d + Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a g)) := by
      field_simp
    linarith
  have h45 : Real.log (M : ℝ) ≤ kappa20 N q t * d * kappa3MulOne F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h39, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h37 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : FinImpFinAddOne N q (kappa5 N t), (d : ℝ) * kappa3MulOne F d :=
          Finset.sum_le_sum fun g _ => h44 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_finImp_kappa5_eq, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h46 : Arithmetic2.logPlus M = Real.log M := by
    unfold Arithmetic2.logPlus
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : FinImpFinAddOne N q (kappa5 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = eq62 g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have h47 : prodMemFilterEqGt N q t hN1 T h6 a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b
        j} := by
      unfold prodMemFilterEqGt
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ x11
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          x11 ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext
                  h))).pow
      · intro v fn94
        obtain ⟨x12, h48⟩ := Finset.mem_filter.mp fn94
        apply asIdeal_pow_dvd_span
        have hf : h6 v = g.1 := by rw [← h48]; rfl
        have he : (g.2 i : ℕ) = divSupLeDef (kappa4 N t) (a v) i := by rw [← h48]; rfl
        have h1 := x6 v x12 i b
        rw [hf] at h1
        have h49 : sumFinMul B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞
            F) : F) := by
          simp only [sumFinMul, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h49] at h1
        have h50 : supLePow (kappa4 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h11 v]) _) (pow_le_pow_right₀ (h11 v).le
            h50))
    have h51 : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ kappa5 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have h52 : Ideal.span {eq62 g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (prodMemFilterEqGt N q t hN1 T h6 a g ^ _)]
      exact mul_dvd_mul h51 h47
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp h52
  choose x13 x14 using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ kappa15 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, eq62 g' ^ kappa9MulSumSubOne N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨eqGtDivSup N q t hN1 h6 a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (eqGtDivSup N q t hN1 h6 a v), prodMemFilterEqGt N q t hN1 T
        h6 a g' ^ kappa9MulSumSubOne N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have fn94 := mem12 v (T.filter (fun v' => eqGtDivSup N q t hN1 h6 a v' =
          g')) (fun v' => supLePow (kappa4 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp fn94).2.symm
    obtain ⟨z, x15, x16⟩ := SetLike.not_le_iff_exists.mp hnot
    apply le57 v z _ _ x16
    have e1 : ∀ g', Ideal.span {eq62 g' ^ kappa9MulSumSubOne N q t g'} =
        prodMemFilterEqGt N q t hN1 T h6 a g' ^ kappa9MulSumSubOne N q t g' * m g' ^ kappa9MulSumSubOne N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have h52 : Ideal.span {∏ g' ∈ Finset.univ.erase (eqGtDivSup N q t hN1 h6 a v), eq62 g' ^
        kappa9MulSumSubOne N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (eqGtDivSup N q t hN1 h6 a v), prodMemFilterEqGt N q t hN1 T h6 a g' ^
            kappa9MulSumSubOne N q t g') *
          Ideal.span {((M ^ kappa15 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (eqGtDivSup N q t hN1 h6 a v), m g' ^ kappa9MulSumSubOne N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (eqGtDivSup N q t hN1 h6 a v), Ideal.span {((Ideal.absNorm
              (m g') : ℤ) : 𝓞 F)} ^ kappa15 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (h41 g') _).trans (pow_dvd_pow _ (kappaMul_le_kappa15_2 N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ kappa15 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ kappa15 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h39]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp h52 (Ideal.mul_mem_mul x15 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, x17, x18⟩ := f3 d F hd (FinImpFinAddOne N q (kappa5 N t)) (fun g => eq62 g ^ kappa9MulSumSubOne N q t g)
    (M ^ kappa15 N q t) (fun g => pow_ne_zero _ (h33 g)) (pow_ne_zero _ h40.ne') hW

  have h53 : ∀ g, 0 ≤ NSFactPrimeField.logMaxOne (eq62 g) := fun g => zero_le_logMax (eq62 g)
  have hwb := mul_add_mul_kappa15 N q d t hN hq h8
  have h54 : Arithmetic2.logPlus M ≤ (kappa26 N q d t u : ℝ) * oneAddLog B := by
    have h := h29 (kappa20 N q t * d) 0 (h28 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h46]
    linarith
  have h55 : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h43 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity)
        h27) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h27
    linarith
  have h56 : ∀ g, NSFactPrimeField.logMaxOne (A g) ≤ kappa21 N q d t * J := by
    intro g
    have h1 := x18 g
    have hV : ∑ g', NSFactPrimeField.logMaxOne (eq62 g' ^ kappa9MulSumSubOne N q t g') ≤ kappa15 N q t * (kappa20 N q t * kappa3MulOne F d + 6
        * N * J) := by
      calc ∑ g', NSFactPrimeField.logMaxOne (eq62 g' ^ kappa9MulSumSubOne N q t g') ≤ ∑ g', (kappa15 N q t : ℝ) * NSFactPrimeField.logMaxOne (eq62 g') :=
            Finset.sum_le_sum fun g' _ => (logMax_pow_le_mul _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast kappaMul_le_kappa15_2 N q t g') (h53 g'))
        _ = kappa15 N q t * ∑ g', NSFactPrimeField.logMaxOne (eq62 g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left x10 (Nat.cast_nonneg _)
    have hx : Arithmetic2.logPlus (M ^ kappa15 N q t) ≤ kappa15 N q t * (kappa20 N q t * d * kappa3MulOne F d) := by
      have h57 : (1 : ℝ) ≤ ((M ^ kappa15 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold Arithmetic2.logPlus
      rw [abs_of_pos (by linarith), max_eq_right h57]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h45 (Nat.cast_nonneg _)
    simp only [card_finImp_kappa5_eq] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h29 ((d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d +
        kappa20 N q t + 1) 0
      (h28 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * kappa15 N q t + 1 : ℕ) : ℝ) * J ≤ kappa21 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h27
    push_cast at h5
    linarith
  have h58 : ∀ g i b, NSFactPrimeField.logMaxOne (x13 g i b) ≤ kappa21 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos
          (le_max_left _ _))).mp (x7 b' j))
    have h59 : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ maxOneISup B := fun j => by
      unfold maxOneISup
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have h60 : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h59 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 g))) with hc0
    have h61 : 0 < c0 := Real.exp_pos _
    have h62 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h53 g])
    have x19 := (fieldNumber34 d F hd (eq62 g)).2 (h33 g)
    set Q := (M : ℝ) ^ kappa5 N t * (N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J))) with hQ
    set E := Real.exp (kappa5 N t * (((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 g))) with hE
    have h63 : c0 ^ kappa5 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h64 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J) := one_le_mul_of_one_le_of_one_le h22 e1
      have h65 : (1 : ℝ) ≤ N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) h65
    have h66 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
        (h53 g)))
    have h67 : ∀ φ : F →+* ℂ, ‖φ ((x13 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((eq62 g : 𝓞 F) : F)‖ := by
        have h := x19 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((eq62 g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (h33 g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((eq62 g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h68 : ((M : ℤ) : F) ^ kappa5 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((eq62 g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((x13 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (x14 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h68
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ kappa5 N t ≤ ‖φ ((eq62 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one h61.le h62 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ h61.le
            hw _)
      have h69 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h69] at hn
      have x20 := norm_nonneg (φ ((x13 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((x13 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((x13 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t ≤
              ‖φ ((x13 g i b : 𝓞 F) : F)‖ * ‖φ ((eq62 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce x20
          _ = (M : ℝ) ^ kappa5 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h60) (pow_nonneg (by linarith) _)
      calc ‖φ ((x13 g i b : 𝓞 F) : F)‖ = ‖φ ((x13 g i b : 𝓞 F) : F)‖ * (c0 ^ kappa5 N t * E) := by
             rw [h63, mul_one]
        _ = (‖φ ((x13 g i b : 𝓞 F) : F)‖ * c0 ^ kappa5 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have h70 := logMax_le_log (x13 g i b) (Q * E) (one_le_mul_of_one_le_of_one_le h64
        h66) h67
    have h71 : Real.log (Q * E) = kappa5 N t * Real.log M + (Real.log N + (Real.log (maxOneISup B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + kappa5 N t * (((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ kappa5 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by
          linarith) (Real.exp_pos _)
      have h72 : (0 : ℝ) < N * (maxOneISup B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h72).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne'
          h72.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by
            linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h71] at h70
    have h73 : (kappa5 N t : ℝ) * Real.log M ≤ kappa5 N t * (kappa20 N q t * d * kappa3MulOne F d) :=
      mul_le_mul_of_nonneg_left h45 (Nat.cast_nonneg _)
    have h74 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h75 : Real.log (maxOneISup B) ≤ oneAddLog B := by rw [hH]; linarith
    have field103 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have x21 := mul_le_mul_of_nonneg_right field103 h27
    have h76 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have h77 : ((d : ℝ) - 1) * NSFactPrimeField.logMaxOne (eq62 g) ≤ d * (kappa3MulOne F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h43 g) (h53 g) (by positivity)
    have x22 := mul_le_mul_of_nonneg_left h77 (Nat.cast_nonneg (kappa5 N t))
    have h78 : (N : ℝ) ≤ N * oneAddLog B := le_mul_of_one_le_right (by positivity) h25
    have h4 := h29 (kappa5 N t * kappa20 N q t * d + kappa5 N t * d) (N + 1) (h28 _ _ (by omega) (by
        omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * kappa5 N t * d : ℕ) : ℝ) * J ≤ kappa21 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h27
    push_cast at h5
    linarith

  have x23 : (kappa9 N q t : ℝ) * sumMemSum T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8 N q * J ≤ ∑ g, (kappa9MulSumSubOne N q t g : ℝ) * Real.log |(Algebra.norm ℤ (eq62 g) :
          ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (kappa4 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (kappa4 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold kappa4
        push_cast
        ring
      rw [e]
    have x24 : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le x5
    have h1 := hTS N d (kappa4 N t) (kappa9 N q t) (kappa8 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) h10 (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
      (by positivity) h27 (fun P => hlg P.1) hΔ x24
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
          v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((kappa9 N q t : ℝ) * (((∑ i, divSupLeDef (kappa4 N t) (a P.1) i : ℕ) : ℝ) -
        1) - kappa8 N q) *
          (supLePow (kappa4 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((kappa9 N q t : ℝ) * (((∑ i, divSupLeDef (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8
            N q) *
          (supLePow (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((kappa9 N q t : ℝ) * (((∑ i, divSupLeDef (kappa4 N t) (a v) i :
          ℕ) : ℝ) - 1) -
        kappa8 N q) * (supLePow (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : sumMemSum T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal) := by
      unfold sumMemSum
      refine Finset.sum_congr rfl fun v fn94 => ?_
      have h2 := x3 v fn94
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h79 : ∀ v, (kappa9MulSumSubOne N q t (eqGtDivSup N q t hN1 h6 a v) : ℝ) = max 0 ((kappa9 N q t : ℝ) *
        (((∑ i, divSupLeDef (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) := fun v =>
      mul_sub_one_sub (kappa9 N q t) (∑ i, divSupLeDef (kappa4 N t) (a v) i) (kappa8 N q)
    have x25 : ∑ g, (kappa9MulSumSubOne N q t g : ℝ) * Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a
        g)) = ∑ v ∈ T,
        max 0 ((kappa9 N q t : ℝ) * (((∑ i, divSupLeDef (kappa4 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8 N q) *
          (supLePow (kappa4 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (kappa9MulSumSubOne N q t g : ℝ) * Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a
             g)) = ∑ g, ∑ v ∈ T.filter (fun v => eqGtDivSup N q t hN1 h6 a v = g),
            (kappa9MulSumSubOne N q t (eqGtDivSup N q t hN1 h6 a v) : ℝ) * (supLePow (kappa4 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [h18 g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v fn94 => ?_
            rw [(Finset.mem_filter.mp fn94).2]
            ring
        _ = ∑ v ∈ T, (kappa9MulSumSubOne N q t (eqGtDivSup N q t hN1 h6 a v) : ℝ) * (supLePow (kappa4 N t) (a
            v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T
                  (eqGtDivSup N q t hN1 h6 a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h79 v]
    have x26 : ∑ g, (kappa9MulSumSubOne N q t g : ℝ) * Real.log (Ideal.absNorm (prodMemFilterEqGt N q t hN1 T h6 a
        g)) ≤
        ∑ g, (kappa9MulSumSubOne N q t g : ℝ) * Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (h15 g) (le_mul_of_one_le_right (h15 g).le (h38 g))
    have h65 : (kappa9 N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = kappa9 N q t * d * J / (4 * ((t :
        ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨eq62, fun x => x13 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { neZero7 := h40.ne'
      logPlusLe2 := h54
      neZero := h33
      powMulSumMul := fun g i b => x14 g i b
      sumMulProdMemErase := by
        have h := x17
        push_cast at h
        exact h
      logMaxLeMulAddMul := h55
      logMaxLeMul2 := fun x => h58 x.1 x.2.1 x.2.2
      logMaxLeMul5 := h56
      mul2 := x23 }

end ExplicitBounds2.SubspaceTheorem2
