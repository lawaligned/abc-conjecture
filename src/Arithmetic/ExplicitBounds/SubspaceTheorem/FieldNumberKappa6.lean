import Arithmetic.ExplicitBounds.SubspaceTheorem.EmbeddingTheoremImpImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa5
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open _root_.NumberField Matrix NSFinImpFin

namespace NSFinImpFin

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exp_sub_mul_inf_mul_le_iSup2 (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ iSupInfinitePlaceISup A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem zero_le_iSup (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ iSupInfinitePlaceISup A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem le55 {A : ImpImp4 K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : LinearIndependentAndMem A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ fn236 x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem mem_and_sub_mem (A : ImpImp4 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : LinearIndependentAndMem A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, FinImpFinLeImp (eqGtExpSub A b w) (fun l => embeddingTheoremImpImp w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ fn226 A a ∧ g l - x l ∈ absExistsFin x l.val ∧
      ∀ w i, ‖(eqGtExpSub A b w *ᵥ embeddingTheoremImpImp w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have h8 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact zero_le_iSup A b _
  have h9 : ∀ w r l, ‖(eqGtExpSub A b w *ᵥ embeddingTheoremImpImp w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [norm_eqGt_mul_norm_eq, (hx.2 l).2.1]; exact exp_sub_mul_inf_mul_le_iSup2 A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have h10 : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ fn226 A a ∧ G l - x l ∈ absExistsFin x l.val ∧
      ∀ w i, ‖(eqGtExpSub A b w *ᵥ embeddingTheoremImpImp w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have h11 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (eqGtExpSub A b w *ᵥ
            (embeddingTheoremImpImp w (x J) + ∑ l, τ l • embeddingTheoremImpImp w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(eqGtExpSub A b w *ᵥ (embeddingTheoremImpImp w (x J) + ∑ l, τ l • embeddingTheoremImpImp w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, h14, h15⟩ := aux108 (isUnit_eqGt A b w (hA w))
          (linearIndependent_eq_gt_embeddingTheorem hx.1 w) (hπ w) J (h8 J) (fun r => h9 w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then embeddingTheoremImpImp w (G l) else embeddingTheoremImpImp w (x l) := ⟨_, fun _ => rfl⟩
        have h16 : ∀ l : Fin n,
            Y l - embeddingTheoremImpImp w (x l) ∈ spanAbsLt (fun l => embeddingTheoremImpImp w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, h6, ht⟩ := (hG l hl).2.1
            rw [← embeddingTheorem_sub_eq_embeddingTheorem, ht, embeddingTheorem_sum_smul_eq]
            exact sum_smul_mem_spanAbs _ _ fun i hi => by rw [h6 i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, h17, hτ⟩ :=
          fin_le_imp_eq (spanAbs_le_spanAbs _ Y h16 j hu)
        have x2 : ∑ l, τ l • Y l = ∑ l, τ l • embeddingTheoremImpImp w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [h17 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, h17, ?_, ?_⟩
        · rw [← x2, ← hτ]; exact h14
        · rw [← x2, ← hτ]; exact h15
      choose τ h17 h18 h19 using h11
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have h20 : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint h22 using fun l => hcov (ξ l) (h20 l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have h24 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have h25 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have h26 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact h22 l w
        · have h27 : ξ l w = 0 := by
            rw [hξ, h17 w l (not_lt.mp hl)]; simp
          rw [h25 l (not_lt.mp hl), h27, map_zero, sub_zero, norm_zero]; exact hE
      have h28 : ∀ l : Fin n, l.val < j → G l ∈ absExistsFin x j := fun l hl => by
        have h1 := absExists_subset_absExists (show l.val + 1 ≤ j by omega) (mem_absExists_add_one2 x l)
        have h2 := absExists_subset_absExists (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using add_mem_absExists3 h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have h29 : g ∈ fn226 A a := by
        refine add_mem2 (hx.2 J).1 (sum_mem2 _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact smul_mem2 (h24 l) (hG l hl).1
        · rw [h25 l (not_lt.mp hl), zero_smul]; exact zero_fin_imp_mem A a
      have h30 : g - x J ∈ absExistsFin x j := by
        rw [hg, add_sub_cancel_left]
        refine sum_mem_absExists2 _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact smul_mem_absExists3 (h24 l) (h28 l hl)
        · rw [h25 l (not_lt.mp hl), zero_smul]; exact zero_fin_imp_mem_absExists x j
      have h33 : ∀ w i, ‖(eqGtExpSub A b w *ᵥ embeddingTheoremImpImp w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := eqGtExpSub A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (h8 i) (h8 J)
        obtain ⟨B, h34⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [h34]; positivity
        have hy : ‖(M *ᵥ (embeddingTheoremImpImp w (x J) + ∑ l, ξ l w • embeddingTheoremImpImp w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (embeddingTheoremImpImp w (x J) + ∑ l, ξ l w • embeddingTheoremImpImp w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (embeddingTheoremImpImp w (x J) + ∑ l, τ w l • embeddingTheoremImpImp w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have h35 := mul_add_sum_smul (M := M) (Y := embeddingTheoremImpImp w (x J))
                (V := fun l => embeddingTheoremImpImp w (G l)) (τ w) (eqGt_eq_zero A b hw)
                (fun k => embedding_eq_zero2 hw _) (fun l k => embedding_eq_zero2 hw _) (π w i)
              beta_reduce at h35
              rw [h35, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [h18 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              le55 hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact h19 w i
        have hsplit : embeddingTheoremImpImp w g = (embeddingTheoremImpImp w (x J) + ∑ l, ξ l w • embeddingTheoremImpImp w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • embeddingTheoremImpImp w (G l) := by
          rw [hg, embeddingTheorem_add_eq_embeddingTheorem, embeddingTheorem_sum_smul_eq]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have h36 : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embeddingTheoremImpImp w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (h26 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← h34]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (le55 hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [h25 l (not_lt.mp hl), map_zero, zero_sub, hξ, h17 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (embeddingTheoremImpImp w (x J) + ∑ l, ξ l w • embeddingTheoremImpImp w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embeddingTheoremImpImp w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => h36 l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [h34]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ h10)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [h34, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases h37 : l = J
      · subst h37
        rw [Function.update_self]
        exact ⟨h29, h30, h33⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => h37 (Fin.ext h)
          omega
        rw [Function.update_of_ne h37]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (h8 i) (h8 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h10 (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end NSFinImpFin

namespace NSFinImpFin

theorem one_le_abs_discr_abs (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem one_add_pow_mul_exp_mul_one (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (kappa33 C n R d * oneAddLogAbsDiscr K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr_abs K)
  have hs1 : 1 ≤ oneAddLogAbsDiscr K h₁ := by unfold oneAddLogAbsDiscr; linarith
  have h8 : 1 + Real.log |(discr K : ℝ)| ≤ oneAddLogAbsDiscr K h₁ := by unfold oneAddLogAbsDiscr; linarith
  obtain ⟨D, h9⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← h9] at hD h8 ⊢
  obtain ⟨E, h10⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← h10]
  have h11 : 1 ≤ E := by rw [h10]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← h10]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [kappa33]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * oneAddLogAbsDiscr K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * oneAddLogAbsDiscr K h₁ :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      nlinarith [a1, a2]

end NSFinImpFin

theorem fieldNumber_kappa33 {C : ℕ → ℕ} (hP : MatrixFinImp) (hC :
    FieldNumberFieldFinrank2 C) :
    FieldNumberFieldFinrank15 (kappa33 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T x2 x3 hF a b x lam hx
  have hA : ∀ w, IsUnit ((ImpImp4.eqInfEq L T x2 x3).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (eqGtExpSub (ImpImp4.eqInfEq L T x2 x3) b w) (fun l => embeddingTheoremImpImp w (x l))
  obtain ⟨g, hg⟩ := mem_and_sub_mem (ImpImp4.eqInfEq L T x2 x3) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, h6, h8⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => h6 i (Fin.le_def.mp hi), by rw [← h8]; abel⟩
  · rw [← norm_eqGt_mul_norm_eq]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact one_add_pow_mul_exp_mul_one C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact zero_le_iSup _ _ _
    · rw [(hx.2 j).2.1]; exact zero_le_iSup _ _ _

end ExplicitBounds2.SubspaceTheorem2
