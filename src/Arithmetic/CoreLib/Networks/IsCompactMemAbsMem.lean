module

public import Arithmetic.CoreLib.Networks.AbsProdImpPowerOfAbs
import Arithmetic.CoreLib.Networks.SumLogCardAddOne

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V : Type} {arg77 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (arg77 v)] [∀ v, Fintype (Wo v)]

private theorem isCompact_mem_abs_mem (C : SetFlatClosed) (L : List (Struct33 Plane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_flat_eq_gt l) continuous_const

omit [DecidableEq V] in
private theorem zero_lt_one_add (y : V → Plane) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem norm_add_one_mul (y : V → Plane) (m : ℕ) (s : Pred9 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • NSEq26.sumOneOneDef y m s‖ ≤ 1 := by
  have hρ := zero_lt_one_add y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_sumOne_norm_le y s.1).trans (by gcongr; linarith)

private theorem mul_add_mul_add_le_one_sub {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (h6 : M ≤ B) (hφ : φ * M ≤ D * B) (h9 : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have h10 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans h6
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (h6.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg h10 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem not_mul_sub_mul {A f field32 ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (h8 : 8 * ε ≤ field32) (hf : field32 ≤ f)
    (he : e ≤ ε * A) (h9 : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - field32 + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left h8 hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem one_sub_mul_sum (C : SetFlatClosed) [Nonempty V] {T : (∀ v, arg77 v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → Plane) {ord : V → ℕ} {h : ℝ} (hh : ExistsImpZero T ord h) {h9 c : ℝ} (h10 : 0 < h9)
    (h11 : Imp T y (C.F.val (defSumLogStruct T y) - h9) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, arg77 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (defSumLogStruct (U ℓ) y) ≤ C.F.val (defSumLogStruct T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfPerimeter y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases h14 : ∀ ℓ ∈ S, U ℓ = 0
  · have := NSEq26.sum_mem_mul_log hT h0 hh hS fun ℓ hℓ x => by simpa [h14 ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.halfPerimeter y * Real.log 4 := mul_nonneg (zero_le_halfPerimeter y) (Real.log_nonneg (by norm_num))
  have h15 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.halfPerimeter y * Real.log 4 ≤ C.F.val (defSumLogStruct T y) := by
    obtain ⟨ℓ, hℓ, h16⟩ := by simpa only [not_forall] using h14
    linarith [(hU ℓ hℓ).2.2 h16, C.F.zero_le29 (defSumLogStruct (U ℓ) y), mul_le_of_le_one_left h15.le hκ.2.le]
  obtain ⟨ε, hε, x2, h8⟩ : ∃ ε > 0, ε ≤ h9 ∧ 8 * ε ≤ κ * η - Flat.halfPerimeter y * Real.log 4 :=
    ⟨min h9 ((κ * η - Flat.halfPerimeter y * Real.log 4) / 8), lt_min h10 (by linarith), min_le_left _ _,
      by linarith [min_le_right h9 ((κ * η - Flat.halfPerimeter y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.sub_le_of_exists_list (defSumLogStruct T y) hε
  have hρ := zero_lt_one_add y
  have hn₁ := NSEq26.one_le_sumLog (arg77 := arg77) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * NSEq26.sumLogCardAddOne arg77 Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * NSEq26.sumLogCardAddOne arg77 Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, x3, x4, hcov⟩ := NSEq26.aux125 h0 y hR hc (isCompact_mem_abs_mem C L δ) (s := C.F.val (defSumLogStruct T y) - 2 * ε)
    (fun G hG => h11 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, x5⟩ := NSEq26.and_and_le_and (Flat.halfPerimeter (NSEq26.sumOneOneDef y m)) hε x4 r
  obtain ⟨a, ha, x6⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := x6 C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have h6 : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have h17 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (Pred9 V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast card_pred_mul_add (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (Pred9 V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have h18 : 0 < t := by positivity
  obtain ⟨H, happ⟩ := NSEq26.existsAt_defSum_boxProd_eq_gt_fin_imp (C.fn14 _ C.mem) hT h0 y hh hR hS hU h15.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) h18.le x5 (mul_add_mul_add_le_one_sub (C := C₀) hM h6 hφ (by positivity) (by positivity) h17 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (defSumLogStruct T y) - 2 * ε)) _ _ S
    (Integral.boxProd fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ integral_prodImp_powerOf hT hθ)
    ((ExistsImpEqGtDef.existsImp_boxProd a i₀).eq52.ne_zero14 (ha i₀).2) (norm_add_one_mul y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le h17 hn₁)) (NSEq26.defSum_boxProd_eq_gt a hr _) hS
    (fun G hG x7 => by
      obtain ⟨i, hi⟩ := x6 G ⟨hG, x7⟩
      refine le_trans ?_ (C.fn14 G hG (defSumLogStruct (boxProd a) (NSEq26.sumOneOneDef y m)) t h18.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.defSum_le_defSum_boxProd a _ i)) h18.le) happ
  refine not_mul_sub_mul (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε h8 hf ?_
    (e' := t * (Flat.halfPerimeter (NSEq26.sumOneOneDef y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * NSEq26.sumLogCardAddOne arg77 Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (zero_le_halfPerimeter _)).trans (x5 ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) h6)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) h18.le).trans_eq (by ring)

end CoreLib.Networks
