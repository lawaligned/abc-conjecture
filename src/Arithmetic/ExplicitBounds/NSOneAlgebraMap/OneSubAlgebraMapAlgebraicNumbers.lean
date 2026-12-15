import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Eval

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]

private lemma one_algebraMap_algebraicNumbers2_le_one (v : Place2 Ω) (c : AlgebraicNumbers2) : v.1 (algebraMap AlgebraicNumbers2 Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma one_aeval_le_one5 (v : Place2 Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : AlgebraicNumbers2[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using one_algebraMap_algebraicNumbers2_le_one v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma aeval_sub_algebraMap_algebraicNumbers2 (q : AlgebraicNumbers2[X]) (e : AlgebraicNumbers2) (z : Ω) :
    ∃ q' : AlgebraicNumbers2[X], aeval z q - algebraMap AlgebraicNumbers2 Ω (q.eval e) =
        (z - algebraMap AlgebraicNumbers2 Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma aeval_eq_eval₂RingHomComp_eval₂ (F : MvPolynomial (Fin 2) AlgebraicNumbers2) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (eval₂RingHomComp F).eval₂ (aeval x).toRingHom y := by
  rw [eval₂RingHomComp, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma aeval_eq_algebraMap_algebraicNumbers2 (p : AlgebraicNumbers2[X]) (z : Ω) :
    aeval z p = algebraMap AlgebraicNumbers2 Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap AlgebraicNumbers2 Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma set_eval₂_aeval_toRingHom (P : AlgebraicNumbers2[X][X]) (e : AlgebraicNumbers2) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin AlgebraicNumbers2 ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap AlgebraicNumbers2 Ω e) * h := by
  choose q hq using fun j => aeval_sub_algebraMap_algebraicNumbers2 (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin AlgebraicNumbers2 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin AlgebraicNumbers2 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma eq_exp_sub {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem one_sub_algebraMap_algebraicNumbers2 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]
    (F : MvPolynomial (Fin 2) AlgebraicNumbers2) (x y : Ω)
    (e : AlgebraicNumbers2) (hgen : AlgebraicNumbers2⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (eval₂RingHomComp F).leadingCoeff.eval e ≠ 0) (hsep : ((eval₂RingHomComp F).map (evalRingHom e)).Separable)
    (v : Place2 Ω) (fn94 : v.1 (x - algebraMap AlgebraicNumbers2 Ω e) < 1) :
    v.1 (x - algebraMap AlgebraicNumbers2 Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap AlgebraicNumbers2 Ω e with h6
  set A := Algebra.adjoin AlgebraicNumbers2 ({x, y} : Set Ω) with x2
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have h8 : ∀ c : AlgebraicNumbers2, algebraMap AlgebraicNumbers2 Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : AlgebraicNumbers2, c ≠ 0 → v.1 (algebraMap AlgebraicNumbers2 Ω c) = 1 := v.2.2
  have h9 : ∀ c : AlgebraicNumbers2, v.1 (algebraMap AlgebraicNumbers2 Ω c) ≤ 1 := one_algebraMap_algebraicNumbers2_le_one v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap AlgebraicNumbers2 Ω e + u := by rw [h6]; ring
    rw [this]; exact v.1.map_add_le (h9 e) fn94.le
  set P := eval₂RingHomComp F with hP
  have h10 : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← aeval_eq_eval₂RingHomComp_eval₂]; exact hF
  have h11 : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => one_aeval_le_one5 v hvx _
  have h14 : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := aeval_sub_algebraMap_algebraicNumbers2 (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap AlgebraicNumbers2 Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ h14]
    rw [hvc _ h14, v.1.map_mul]
    exact (mul_le_of_le_one_right' (one_aeval_le_one5 v hvx q)).trans_lt fn94
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := h10
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (h11 j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have h15 : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact h9 c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set x3 := P.map (evalRingHom e) with x4
  have h16 : x3.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, x5, hh⟩ := set_eval₂_aeval_toRingHom P e x y
  rw [h10, zero_sub] at hh
  have h17 : aeval y x3 = -(u * h) := by rw [← hh, neg_neg]
  have h18 : v.1 (aeval y x3) < 1 := by
    rw [h17, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (h15 h x5)).trans_lt fn94
  have h19 : ∀ r : AlgebraicNumbers2, v.1 (y - algebraMap AlgebraicNumbers2 Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (h9 _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ x3.roots, v.1 (y - algebraMap AlgebraicNumbers2 Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (x3.roots.map fun r => v.1 (y - algebraMap AlgebraicNumbers2 Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (h19 r) (hno r hr)
    rw [aeval_eq_algebraMap_algebraicNumbers2, v.1.map_mul, hvc _ h16, one_mul, map_multiset_prod, Multiset.map_map]
        at h18
    simp only [Function.comp_def] at h18
    rw [hp] at h18
    exact lt_irrefl _ h18
  set w := y - algebraMap AlgebraicNumbers2 Ω y₀ with h20
  set h22 := algebraMap AlgebraicNumbers2 Ω x3.leadingCoeff * ((x3.roots.erase y₀).map fun r =>
      y - algebraMap AlgebraicNumbers2 Ω r).prod
    with h24
  have h25 : aeval y x3 = w * h22 := by
    rw [aeval_eq_algebraMap_algebraicNumbers2, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        h24, h20]
    ring
  have h26 : h22 ∈ A := by
    refine A.mul_mem (h8 _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (h8 r)
  have h27 : v.1 h22 = 1 := by
    rw [h24, v.1.map_mul, hvc _ h16, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have h28 : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap AlgebraicNumbers2 Ω r = algebraMap AlgebraicNumbers2 Ω (y₀ - r) + w := by rw [h20, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr h28.symm)]
    rwa [hvc _ (sub_ne_zero.mpr h28.symm)]
  have h29 : h22 ≠ 0 := by intro h0; rw [h0, map_zero] at h27; exact zero_ne_one h27
  have h30 : w * h22 = -(u * h) := h25.symm.trans h17

  have h33 : ∀ z ∈ A, ∃ c : AlgebraicNumbers2, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap AlgebraicNumbers2 Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, h6]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, h20]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', h34⟩ := ih'
      refine ⟨c * c', algebraMap AlgebraicNumbers2 Ω c * a' + a * z',
          A.add_mem (A.mul_mem (h8 c) ha') (A.mul_mem ha hz'),
        algebraMap AlgebraicNumbers2 Ω c * b' + b * z', A.add_mem (A.mul_mem (h8 c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [h34, map_mul]; ring
  have h35 : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : AlgebraicNumbers2, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap AlgebraicNumbers2 Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, h36⟩ := h33 a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := h33 s hs
    have hα : a * h22 = algebraMap AlgebraicNumbers2 Ω c * h22 + u * (a₁ * h22 - h * b₁) := by
      rw [h36]; linear_combination b₁ * h30
    have hσ : s * h22 = algebraMap AlgebraicNumbers2 Ω d * h22 + u * (a₂ * h22 - h * b₂) := by
      rw [hseq]; linear_combination b₂ * h30
    have h37 : a₂ * h22 - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ h26) (A.mul_mem x5 hb₂)
    have h38 : a₁ * h22 - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ h26) (A.mul_mem x5 hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s h22, hvs, h27, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (h15 _ h37)).trans_lt fn94))
    have hD0 : algebraMap AlgebraicNumbers2 Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap AlgebraicNumbers2 Ω d * (a₁ * h22 - h * b₁) - algebraMap AlgebraicNumbers2 Ω c * (a₂ * h22 - h * b₂),
      A.sub_mem (A.mul_mem (h8 d) h38) (A.mul_mem (h8 c) h37), algebraMap AlgebraicNumbers2 Ω d * h22 * s,
      A.mul_mem (A.mul_mem (h8 d) h26) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, h27, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap AlgebraicNumbers2 Ω d) * hα - (algebraMap AlgebraicNumbers2 Ω c) * hσ

  have h39 : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz h40
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := h35 a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact h15 a' ha'
      obtain ⟨m, hm⟩ := eq_exp_sub ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, h41⟩ := eq_exp_sub ((Valuation.ne_zero_iff _).mpr hu0) fn94.le
      have h42 : mu ≠ 0 := by rintro rfl; rw [h41] at fn94; simp at fn94
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, h41, hm, ← WithZero.exp_add, WithZero.exp_inj] at h40
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (h15 a' ha')).trans_lt fn94
  have h43 : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := eq_exp_sub ((Valuation.ne_zero_iff _).mpr hg0) (h15 g hg)
    simpa using h39 n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have h44 : π ∈ AlgebraicNumbers2⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp h44
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h45 : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := h43 g hg hg0
  obtain ⟨j, hj⟩ := h43 t ht h45
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj h45
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, h41⟩ := eq_exp_sub ((Valuation.ne_zero_iff _).mpr hu0) fn94.le
    rw [h41, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [h41, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end ExplicitBounds2.NSOneAlgebraMap
