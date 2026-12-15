import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber17
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

namespace NSEq28

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem eq_abs (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem zero_le3 (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem le_one8 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
theorem infiniteNorm2_eq_gt_eq {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infiniteNorm2 w (fun i => (x i : K)) = iSupFinAbs x := by
  unfold infiniteNorm2 iSupFinAbs
  simp only [eq_abs]

theorem prod_le_one2 {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem relativeLogHeight2_eq_gt_le {n : ℕ} (x : Fin n → ℤ) :
    relativeLogHeight2 (fun i => (x i : K)) ≤ iSupFinAbs x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ iSupFinAbs x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finiteNorm2 v (fun i => (x i : K)) ≤ 1 :=
    prod_le_one2 (fun v => Real.iSup_nonneg fun i => zero_le3 v _)
      fun v => Real.iSup_le (fun i => le_one8 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infiniteNorm2 w (fun i => (x i : K)) ^ w.mult =
      iSupFinAbs x ^ Module.finrank ℚ K := by
    simp only [infiniteNorm2_eq_gt_eq]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold relativeLogHeight2
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem relativeLogHeight2_eq_mulHeight2 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight2 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem mulHeight_elim_sub_eq {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem eq101 (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem ne_zero_and_eq_of_exists_fin {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight2 y ≤ affineHeight2 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, h9⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h9.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, h9]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h9, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, h9] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := mulHeight_elim_sub_eq hx
    unfold affineHeight2
    rw [relativeLogHeight2_eq_mulHeight2 hu0, relativeLogHeight2_eq_mulHeight2 hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem le_factorialMul_mul_one (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {h9 hy hL' hL h10 h11 : ℝ} (hz : h9 ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + h10)) (h6 : hL' ≤ hL) (h8 : 0 ≤ hL')
    (h14 : 0 ≤ h10) (h15 : h10 ≤ C d * (1 + h11)) (hDF : 0 ≤ h11) :
    h9 ≤ factorialMulAdd A C n R d t * (1 + hL + h11) := by
  have h16 : 0 ≤ hL := h8.trans h6
  have h17 : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + h11 := by linarith
  have h18 : 0 ≤ 1 + hL' + h10 := by linarith
  have h19 : 1 + hL' + h10 ≤ ((C d : ℝ) + 1) * (1 + hL + h11) := by
    nlinarith [mul_nonneg h17 h16]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h20 : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have h22 : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h24 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have h25 : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + h11))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + h10)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul h20 h19 h18 h22)
          (mul_nonneg (by positivity) h18) h24
  have h26 : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + h11) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + h11) := le_mul_of_one_le_right h24 hB1
  have hq : ((factorialMulAdd A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold factorialMulAdd
    push_cast
    ring
  rw [hq]
  calc h9 ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + h11))) + (d.factorial : ℝ) * (1 + hL + h11) :=
        add_le_add h25 h26
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + h11))) + (d.factorial : ℝ) * (1 + hL + h11) +
          (1 + hL + h11) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end NSEq28

open NSEq28 in
theorem impLe2 : ImpLeImpImpFieldNumberImp := by
  intro A C hNF x2 x3 h9 x4 n R d t hn F _ _ hF σ L f x5 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, h10, hdisc⟩ := x2 d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at h10
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have h11 : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq h11)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose mapEqGtZeroOne h14 using fun w : InfinitePlace M => eq101 M w.embedding τ
  let f3 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, mapEqGtZeroOne w)
  let f4 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have h15 : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have f5 : Frames2 L' ∅ f3 f4 := by
    refine ⟨fun w => ?_, fun v fn94 => by simp at fn94⟩
    have h16 : (fun i => L' (f3 w i)) =
        (((mapEqGtZeroOne w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [f3, hL', Matrix.row]
    rw [h16, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp x5
  have h17 : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (f3 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show f3 w i = P (f i, mapEqGtZeroOne w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, h14, hτ']
  have hnI : ∀ w : InfinitePlace M, infiniteNorm2 w xM = iSupFinAbs x := fun w => infiniteNorm2_eq_gt_eq w x
  have hlhs : lhs L' ∅ f3 f4 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / iSupFinAbs x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [h17, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ iSupFinAbs x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold iSupFinAbs; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have h18 : 0 < iSupFinAbs x := one_pos.trans_le hS1
  have h19 : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / iSupFinAbs x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) h18.le
  have x6 : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / iSupFinAbs x ≤
      iSupFinAbs x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add h18, Real.rpow_neg h18.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg h18.le n)
  have hrel : relativeLogHeight2 xM ≤ iSupFinAbs x ^ e := by
    have h := relativeLogHeight2_eq_gt_le (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, x7, -⟩ := fieldNumber30
  have h20 : 0 < relativeLogHeight2 xM := (hpos M n xM h15).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ f3 f4 xM ≤ relativeLogHeight2 xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (iSupFinAbs x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ h19 x6 e
      _ = (iSupFinAbs x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast h18.le, ← Real.rpow_natCast_mul h18.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos h20 hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      affineHeight2 y ≤ (A n (R * e) e t : ℝ) * oneAddListHeight2AddLog L' ∅ := by
    by_cases h22 : (A n (R * e) e t : ℝ) * oneAddListHeight2AddLog L' ∅ < affineHeight2 xM
    · exact hNF n (R * e) e t hn M he L' ∅ f3 f4 f5 xM h15 hineq h22
    · push Not at h22
      obtain ⟨u, hu0, h24, h25⟩ := ne_zero_and_eq_of_exists_fin hn h15
      exact ⟨u, hu0, h24, h25.trans h22⟩
  obtain ⟨z, x8, hzx, h26⟩ := x4 M n x y hy0 hyx
  refine ⟨z, x8, hzx, ?_⟩
  rw [he] at h26
  have h27 : ∀ k, formHeight2 (L' k) = formHeight2 (L (P.symm k).1) := by
    intro k
    unfold formHeight2
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (h9 M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (x3 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have h6 : listHeight2 L' ≤ listHeight2 L := by
    have h0 := (x7 F n R L ∅).2.2.1
    unfold listHeight2 at h0 ⊢
    exact Real.iSup_le (fun k => (h27 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have h8 : 0 ≤ listHeight2 L' := (x7 M n (R * e) L' ∅).2.2.1
  have h28 : oneAddListHeight2AddLog L' ∅ = 1 + listHeight2 L' + Real.log |(discr M : ℝ)| := by
    unfold oneAddListHeight2AddLog prodMemAbsNorm
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [h28] at hyh
  exact le_factorialMul_mul_one A C n R d t e h10 h26 hyh h6 h8 (x7 M n (R * e) L' ∅).1 hdisc
    (x7 F n R L ∅).1

end ExplicitBounds2.SubspaceTheorem2
