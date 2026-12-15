import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem one_lt_absNorm2 (v : FinitePlace K) : 1 < absNormAsIdealDef v := by
  unfold absNormAsIdealDef
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem eq_absNorm_pow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = absNormAsIdealDef v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [absNormAsIdealDef]

private theorem le_one6 (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem absNorm_asIdeal_mul_absNorm (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * absNormAsIdealDef v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := one_lt_absNorm2 v
  have h8 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := eq_absNorm_pow v h8
  rw [hk] at hlt ⊢
  have h6 : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc absNormAsIdealDef v ^ k * absNormAsIdealDef v = absNormAsIdealDef v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem isIntegral2 {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem one_le_finiteNorm2_cons_one_fin_add (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem one_le_infiniteNorm2_cons_one_fin_add (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem le_finiteNorm2_2 (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem finiteNorm2_cons_one_fin_add_one_imp (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) = absNormAsIdealDef v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := one_le_finiteNorm2_cons_one_fin_add v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := eq_absNorm_pow v hyi
  have hN := one_lt_absNorm2 v
  have h6 : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg h6]

private theorem finitePlace_abs_one_lt (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v fn94 => ?_
    simp [hx] at fn94
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v fn94 => ne_of_gt fn94

private theorem zero_lt_and_isIntegral_mul_and_eq (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => finiteNorm2_cons_one_fin_add_one_imp v l
  have h8 : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => finitePlace_abs_one_lt (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ absNormAsIdealDef v ^ e v := by
    intro v j
    rw [← he v]
    have h := le_finiteNorm2_2 v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ h8.toFinset := by
    intro v fn94
    rw [Function.mem_mulSupport] at fn94
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (one_le_finiteNorm2_cons_one_fin_add v l) (Ne.symm fn94)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ h8.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply isIntegral2
    intro v
    rw [map_mul]
    by_cases fn94 : v ∈ h8.toFinset
    · rw [← Finset.mul_prod_erase _ _ fn94, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := absNorm_asIdeal_mul_absNorm v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have x2 := le_one6 v
        (∏ u ∈ h8.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := one_lt_absNorm2 v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ h8.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * absNormAsIdealDef v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left x2 (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * absNormAsIdealDef v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact fn94 ((Set.Finite.mem_toFinset h8).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (le_one6 v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, absNormAsIdealDef]

private theorem infiniteNorm2_cons_one_fin_add_one_imp (w : InfinitePlace K) (l : Fin n → K) :
    infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infiniteNorm2_cons_one_fin_add u l)
  have h0 := one_le_infiniteNorm2_cons_one_fin_add w l
  calc infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem one_le_prod_infinitePlace_infiniteNorm2_cons (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infiniteNorm2_cons_one_fin_add u l)

private theorem le_prod_infinitePlace_infiniteNorm2 (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (infiniteNorm2_cons_one_fin_add_one_imp (InfinitePlace.mk φ) l)

theorem fieldNumber_eq_gt : FieldNumberFieldFinrank6 fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 x2 h8 using fun r => zero_lt_and_isIntegral_mul_and_eq (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm2 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + listHeight2 L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + listHeight2 L)) := by
    intro r
    have hQ := one_le_prod_infinitePlace_infiniteNorm2_cons (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm2 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [h8 r, relativeLogHeight2, mul_comm]
    have hpos : 0 < relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have h9 : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have h10 : Real.log (relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * formHeight2 (L r) := by
      rw [formHeight2, affineHeight2, hd]; field_simp
    have hh : formHeight2 (L r) ≤ listHeight2 L := le_ciSup (f := fun r => formHeight2 (L r))
      (Set.finite_range _).bddAbove r
    have hle : relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + listHeight2 L)) := by
      rw [← Real.exp_log hpos, h10]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨x2 r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + listHeight2 L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (le_prod_infinitePlace_infiniteNorm2 (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + listHeight2 L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end ExplicitBounds2.SubspaceTheorem2
