import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa6
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa2
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber17

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2

namespace NSAddLeAdd

variable {F : Type} [Field F] [NumberField F]

theorem le54 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem le50 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem le_exp_logMax2 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (NSFactPrimeField.logMaxOne x) := by
  unfold NSFactPrimeField.logMaxOne
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (le50 w _).trans (le_max_right _ _)

theorem logMax_le4 (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : NSFactPrimeField.logMaxOne x ≤ A := by
  unfold NSFactPrimeField.logMaxOne
  have hh := le54 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem zero_le_logMax3 (x : 𝓞 F) : 0 ≤ NSFactPrimeField.logMaxOne x :=
  Real.log_nonneg (le_max_left _ _)

theorem add_le_add2 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem sub_le_add2 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem eq308 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem embedding_eq_zero {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem false8 (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have h14 : (0 : ℝ) < 2 * d + 2 := by positivity
  have h15 : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have h16 : 0 < q := div_pos hm h14
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, eq308]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := sub_le_add2 w _ _
  have h17 : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have h18 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have h19 : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := sub_le_add2 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, eq308]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem aux74 (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ n2 : ℕ, n2 ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + n2 * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (false8 w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (false8 w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have h14 : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨n2, x2, h15⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨n2, by simpa [Nat.lt_succ_iff] using x2, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact h15 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨x2, hlt⟩⟩)

theorem sub_one_mul_sub (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (h14 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have h15 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) h15) (sub_nonneg.2 h14)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem infiniteNorm2_eq_max_zero (w : InfinitePlace F) (x : Fin 2 → F) : infiniteNorm2 w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm2
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem ne_zero_and_mul_and (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ affineHeight2 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (affineHeight2 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * affineHeight2 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with x2
  have h6 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => h6 (by simpa [x2] using congrFun h 0)
  obtain ⟨μ, hμ, hint, h8, hfin⟩ := fieldNumber_kappa36 2 d F hd X hX
  have hC : ((kappa36 d : ℕ) : ℝ) = 2 * d + 2 := by simp [kappa36]
  rw [hC] at h8 hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have h14 : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have h15 : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ h6 h1
  have h16 := NumberField.absNorm_mul_finprod_finitePlace_eq_one h15
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with x3
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finiteNorm2 v (μ • X) with h17
  have h18 : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [h17]
    congr 1
    funext v
    unfold finiteNorm2
    rw [← hY]
  rw [h18] at h16
  have hP0 : 0 ≤ P := finprod_nonneg fun v => NSAlgebraMapLe.zero_le_finiteNorm2_2 v _
  have h19 : N ≠ 0 := by
    intro h
    rw [h] at h16
    simp at h16
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 h19
  have h9 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h10 : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← h16]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have h11 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) h10
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h9 hP0]
  have h20 : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at h16; simp at h16)
  have hrel := (fieldNumber30.2.2.1 F 2 (μ • X) h14).1
  have oneAddListHeight2_2 := (fieldNumber30.2.2.1 F 2 X hX).2
  have h22 := fieldNumber30.1 F 2 X μ hμ
  have h24 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h25 : Real.log (relativeLogHeight2 (μ • X)) = d * affineHeight2 X := by
    rw [← h22]
    unfold affineHeight2
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm2 w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [infiniteNorm2_eq_max_zero]
    rfl
  have h26 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact NSAlgebraMapLe.zero_lt_infiniteNorm2 w _ h14
  have h27 : relativeLogHeight2 (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold relativeLogHeight2
    rw [h17]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, h11, oneAddListHeight2_2, fun w => by
      rw [← hm]; exact h8 w, ?_⟩
  have h28 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (h26 w) _
  have hsplit : Real.log (relativeLogHeight2 (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [h27, Real.log_mul h28.ne' h20.ne',
      Real.log_prod (fun w _ => (pow_pos (h26 w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have h29 : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end NSAddLeAdd

set_option maxHeartbeats 1000000 in
open NSAddLeAdd in
theorem fieldNumber49 : FieldNumberFieldFinrank32 := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, h11, oneAddListHeight2_2, h8, hsum⟩ :=
    ne_zero_and_mul_and d hd ξ₁ ξ₂ hξ
  set h := affineHeight2 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with x2
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have h14 : 1 ≤ s0 := by
    have := Real.log_nonneg (NSAlgebraMapLe.one_le_abs_discr_abs (K := F))
    linarith
  have h15 : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : kappa3MulOne F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [kappa3MulOne, kappa3]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with h16
  have h17 : 0 < C := by positivity
  have h9 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h10 : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 h11
  have h6 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have h18 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ h6
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with h19
  have h20 : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 h18) (le_max_left _ _)
  have h22 : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have h24 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have h25 : ∀ w, M w ≤ Real.exp (h + C * s0) := h8
  have h26 : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := sub_one_mul_sub d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (h20 w) (h25 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have h27 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (h20 w)]
    exact Real.exp_le_exp.2 (h26 w)
  obtain ⟨n2, h28, h29⟩ := aux74 d hd (a : F) (a' : F) h20
  set cc : 𝓞 F := a' + (n2 : 𝓞 F) * a with h30
  have h33 : (cc : F) = a' + (n2 : F) * a := by rw [h30]; push_cast; ring
  have h34 : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [h33]; exact h29 w
  have h35 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (h20
      w) h17) (h34 w)
  have h36 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (h35 w)
  have h37 : cc ≠ 0 := fun h => h36 (by rw [h]; simp)
  have h38 : (n2 : ℝ) ≤ d := by exact_mod_cast h28
  have h39 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [h33]
    calc w ((a' : F) + n2 * a) ≤ w (a' : F) + w ((n2 : F) * a) := add_le_add2 w _ _
      _ = w (a' : F) + n2 * w (a : F) := by rw [map_mul, eq308]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), h22 w, h24 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * n2, c₁, by rw [← hc, h30]; ring⟩
  have h40 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, x3, hβ⟩ := fieldNumber_kappa32 d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => embedding_eq_zero hw _)
  have hK : ((kappa32 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [kappa32]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with h41
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, x3⟩, rfl⟩
  have h42 : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, constantH⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * n2) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * n2) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [constantH]
    rw [h33, ha, ha'] at h40
    linear_combination h40
  have h43 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ h36]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination h40
  have h44 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have h45 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h46 : C * s0 ≤ kappa3MulOne F d := by rw [hS, h16]; nlinarith
  have h47 : C * s0 + d ≤ kappa3MulOne F d := by rw [hS, h16]; nlinarith
  have h48 : K * s0 + d + C * s0 ≤ kappa3MulOne F d := by rw [hS, h16, h41]; nlinarith
  have h49 : (K + C) * s0 + (2 * d + 2) ≤ kappa3MulOne F d := by rw [hS, h16, h41]; nlinarith
  have h50 : (d : ℝ) * (C * s0) ≤ kappa3MulOne F d := by rw [hS, h16]; nlinarith
  have hS0 : 0 ≤ kappa3MulOne F d := le_trans (by positivity) h46
  have hA : 0 ≤ h + kappa3MulOne F d := by linarith
  have h51 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := h39 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul h45 (h25 w) (h20 w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have h52 : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], NSFactPrimeField.logMaxOne x ≤ h + kappa3MulOne F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine logMax_le4 _ hA fun w => ?_
      exact (h22 w).trans ((h25 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine logMax_le4 _ hA fun w => ?_
      exact (h51 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine logMax_le4 _ hA fun w => ?_
      rw [h43, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (h42 w) (h51 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + kappa3MulOne F d) := Real.exp_le_exp.2 (by linarith)
    · refine logMax_le4 _ hA fun w => ?_
      rw [h44]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have h53 : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (h42 w) ((h22 w).trans (h25 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have h54 : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, eq308, div_le_iff₀ (h35 w)]
        have h55 : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [h16]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul h55 h10 (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [h41, h16]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := h34 w
          rw [div_le_iff₀ h17] at this
          linarith [h27 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 h17
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            sub_le_add2 w _ _
        _ ≤ E + E := add_le_add h54 h53
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + kappa3MulOne F d) := Real.exp_le_exp.2 (by linarith)
  have h56 : NSFactPrimeField.logMaxOne g ≤ max (NSFactPrimeField.logMaxOne ξ₁) (NSFactPrimeField.logMaxOne ξ₂) + kappa3MulOne F d := by
    set L := max (NSFactPrimeField.logMaxOne ξ₁) (NSFactPrimeField.logMaxOne ξ₂) with hL
    have h57 : 0 ≤ L := le_trans (zero_le_logMax3 ξ₁) (le_max_left _ _)
    refine logMax_le4 _ (by linarith) fun w => ?_
    have h58 : 0 < w μ := w.pos_iff.2 hμ
    have h59 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((le_exp_logMax2 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((le_exp_logMax2 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have h60 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [h19, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ h58.le).symm
    have h61 : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [h60, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, eq308]
      rw [e]
      exact mul_le_mul h10 h59 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have h62 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (h27 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(h20 w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) h61 (Real.exp_pos _) h62
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + kappa3MulOne F d) := Real.exp_le_exp.2 (by linarith)
  have h63 : (d : ℝ) * h - kappa3MulOne F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have x4 : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← x4, Real.log_prod (fun w _ => (pow_pos (h35 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (h20 w).ne' h17.ne']
      exact Real.log_le_log (div_pos (h20 w) h17) (h34 w)
    have x5 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, x5]
    have h64 : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos h17
      rw [h16] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ kappa3MulOne F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left h64 (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), n2, h28, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, h37, h52, h56, h63⟩
  · unfold Arithmetic2.logPlus
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right h9]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + n2 * ξ₁) = (g : F) * cc := by
      rw [h33, ha, ha']
      linear_combination (-((ξ₂ : F) + n2 * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end ExplicitBounds2.SubspaceTheorem2
