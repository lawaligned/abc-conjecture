import Arithmetic.Criterion

namespace ExplicitBounds2

open Arithmetic2 (logPlus)

private theorem zero_le_logPlus2 (x : ℤ) : 0 ≤ logPlus x := Real.log_nonneg (le_max_left _ _)

private theorem logPlus_le_logPlus2 {x y : ℤ} (h : |x| ≤ |y|) : logPlus x ≤ logPlus y := by
  unfold Arithmetic2.logPlus
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem logPlus_mul_le_logPlus_add_logPlus (x y : ℤ) : logPlus (x * y) ≤ logPlus x + logPlus y := by
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem logPlus_eq_log {n : ℕ} (hn : 1 ≤ n) : logPlus (n : ℤ) = Real.log n := by
  unfold Arithmetic2.logPlus
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem abs_le_abs {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem logPlus_le_logPlus {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : logPlus x ≤ logPlus y :=
  logPlus_le_logPlus2 (abs_le_abs h hy)

private theorem support_primes_eq_gt (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def gcdAModDef (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def gcdBAddGcdA (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem gcdA_mul_add_gcdB {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    gcdAModDef m n * m + gcdBAddGcdA m n * n = 1 ∧ 0 ≤ gcdAModDef m n ∧
      gcdAModDef m n < n ∧ |gcdBAddGcdA m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
  have h6 : 0 ≤ gcdAModDef m n := Int.emod_nonneg _ hn'.ne'
  have h8 : gcdAModDef m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : gcdAModDef m n * m + gcdBAddGcdA m n * n = 1 := by
    unfold gcdAModDef gcdBAddGcdA
    linear_combination m * h2 - h1
  refine ⟨hsum, h6, h8, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have x2 := neg_abs_le m
  have p1 : 0 ≤ gcdAModDef m n * (|m| + m) := mul_nonneg h6 (by linarith)
  have p2 : 0 ≤ gcdAModDef m n * (|m| - m) := mul_nonneg h6 (by linarith)
  have h9 : 0 ≤ ((n : ℤ) - 1 - gcdAModDef m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra! hc
    have h10 : 0 ≤ (-|m| - 1 - gcdBAddGcdA m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have h10 : 0 ≤ (gcdBAddGcdA m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section Sec115

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def factorizationSubFactorization : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def factorizationSubClsProd : ℕ := (factorizationSubFactorization cls a b f).prod (· ^ ·)

private noncomputable def divFactorizationSubCls : ℤ := a f / (factorizationSubClsProd cls a b f : ℤ)

private noncomputable def gcdDivFactorizationCls : ℕ := Int.gcd (divFactorizationSubCls cls a b f) b

private noncomputable def clsDivCls : ℤ := divFactorizationSubCls cls a b f / (gcdDivFactorizationCls cls a b f : ℤ)

private noncomputable def divClsVariable : ℤ := b / (gcdDivFactorizationCls cls a b f : ℤ)

variable {cls a b f}

private theorem cls_eq {p : ℕ} (hp : p ∈ (factorizationSubFactorization cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold factorizationSubFactorization at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem factorizationSub_cls_factorization_eq :
    (factorizationSubClsProd cls a b f).factorization = factorizationSubFactorization cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (cls_eq hp).1

private theorem zero_lt_factorizationSub_cls : 0 < factorizationSubClsProd cls a b f := by
  unfold factorizationSubClsProd Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (cls_eq hp).1.pos _

private theorem factorizationSub_cls_eq_cls (q : Nat.Primes) :
    factorizationSubFactorization cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold factorizationSubFactorization
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem factorizationSub_cls_dvd_natAbs (ha : a f ≠ 0) : factorizationSubClsProd cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (zero_lt_factorizationSub_cls cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [factorizationSub_cls_factorization_eq, Finsupp.le_def]
  intro p
  unfold factorizationSubFactorization
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem cls_eq_and_factorization {p : ℕ} (hp : p.Prime) (h : p ∣ factorizationSubClsProd cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (factorizationSubClsProd cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (zero_lt_factorizationSub_cls cls a b f).ne' h
  rw [factorizationSub_cls_factorization_eq] at h1 ⊢
  obtain ⟨_, hc⟩ := cls_eq (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold factorizationSubFactorization at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem isCoprime_factorizationSub_cls_factorizationSub {f f' : φ} (h : f ≠ f') :
    IsCoprime (factorizationSubClsProd cls a b f : ℤ) (factorizationSubClsProd cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((cls_eq_and_factorization hp h1).1.symm.trans (cls_eq_and_factorization hp h2).1))

private theorem aux354 (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (h9 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := factorizationSubClsProd cls a b f
    let B := divClsVariable cls a b f
    0 < (u : ℤ) ∧ clsDivCls cls a b f * u * b = B * a f ∧
      gcdAModDef (B * d f) u * B * d f + gcdBAddGcdA (B * d f) u * u = 1 ∧
      logPlus u ≤ logPlus (a f) ∧ logPlus (clsDivCls cls a b f) ≤ logPlus (a f) ∧ logPlus B ≤ logPlus b ∧
      logPlus (gcdAModDef (B * d f) u) ≤ logPlus (a f) ∧
      logPlus (gcdBAddGcdA (B * d f) u) ≤ logPlus b + logPlus (d f) + 1 := by
  intro u B
  have hu : 0 < u := zero_lt_factorizationSub_cls cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (factorizationSub_cls_dvd_natAbs ha)
  have h10 : divFactorizationSubCls cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < gcdDivFactorizationCls cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : clsDivCls cls a b f * gcdDivFactorizationCls cls a b f = divFactorizationSubCls cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * gcdDivFactorizationCls cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h11 : divFactorizationSubCls cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← h10, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have h14 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu h15 => ?_)
    obtain ⟨hc, hlt, h16⟩ := cls_eq_and_factorization hp hpu
    change u.factorization p = _ at h16
    rw [Int.natAbs_mul] at h15
    rcases (Nat.Prime.dvd_mul hp).mp h15 with x2 | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h11) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have h17 := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h11)
        (Int.natAbs_ne_zero.mpr hb))
      have h18 : (divFactorizationSubCls cls a b f).natAbs * u = (a f).natAbs := by
        rw [← h10, Int.natAbs_mul, Int.natAbs_natCast]
      have h19 : B.natAbs * gcdDivFactorizationCls cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 h17
      rw [h18] at e1
      rw [h19] at e2
      have x3 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) x2
      have m2 : min ((divFactorizationSubCls cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (gcdDivFactorizationCls cls a b f).factorization p := h17.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h6, h8, x4⟩ := gcdA_mul_add_gcdB (mul_ne_zero hB0 h9) hu hcop
  have h20 : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ abs_le_abs hua ha
  refine ⟨hu', ?_, by linear_combination hbz, logPlus_le_logPlus hua ha,
    logPlus_le_logPlus ⟨gcdDivFactorizationCls cls a b f * u, by linear_combination -h10 - (u : ℤ) * hA⟩ ha,
    logPlus_le_logPlus h14 hb, logPlus_le_logPlus2 (by rw [abs_of_nonneg h6]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * h10
  · calc logPlus (gcdBAddGcdA (B * d f) u) ≤ logPlus (B * d f) := logPlus_le_logPlus2 x4
      _ ≤ logPlus B + logPlus (d f) := logPlus_mul_le_logPlus_add_logPlus _ _
      _ ≤ logPlus b + logPlus (d f) + 1 := by linarith [logPlus_le_logPlus h14 hb]

private theorem padicValRat_cls_div_mul [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((factorizationSubClsProd cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have h9 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have fn94 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [fn94]; push_cast; ring
    _ ≤ ((factorizationSubClsProd cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [factorizationSub_cls_factorization_eq, factorizationSub_cls_eq_cls]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((factorizationSubClsProd cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((factorizationSubClsProd cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) h9) (Finset.mem_univ _)

private theorem sum_primes_padicValRat_cls [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, logPlus (factorizationSubClsProd cls a b f : ℤ) := by
  have hfin f := (support_primes_eq_gt (factorizationSubClsProd cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((factorizationSubClsProd cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((factorizationSubClsProd cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (padicValRat_cls_div_mul hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((factorizationSubClsProd cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, logPlus (factorizationSubClsProd cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(support_primes_eq_gt _).2,
            logPlus_eq_log (zero_lt_factorizationSub_cls cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => zero_le_logPlus2 _

end Sec115

theorem zero_lt_and_mul_of_exists_lam {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (h9 : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ logPlus (u f) ≤ logPlus (a f) ∧ logPlus (A f) ≤ logPlus (a f) ∧
        logPlus (B f) ≤ logPlus b ∧ logPlus (lam f) ≤ logPlus (a f) ∧ logPlus (mu f) ≤ logPlus b + logPlus (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, logPlus (u f) :=
  ⟨fun f => factorizationSubClsProd cls a b f, clsDivCls cls a b, divClsVariable cls a b,
    fun f => gcdAModDef (divClsVariable cls a b f * d f) (factorizationSubClsProd cls a b f),
    fun f => gcdBAddGcdA (divClsVariable cls a b f * d f) (factorizationSubClsProd cls a b f),
    fun f => aux354 d hb (h9 f).1 (h9 f).2 hd, fun _ _ h => isCoprime_factorizationSub_cls_factorizationSub h,
    sum_primes_padicValRat_cls hb fun f => (h9 f).1⟩

end ExplicitBounds2
