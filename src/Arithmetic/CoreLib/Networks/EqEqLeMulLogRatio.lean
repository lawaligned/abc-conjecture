module

public import Arithmetic.CoreLib.Networks.EqCMFieldPropertiesEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAbsInlFalse
open NSFinsetInlFalse
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset BitIdx} {E : Finset ℝ}

theorem aux_andAnd [DecidableEq ρ] [DecidableEq ρ'] {Q : VarPath BitIdx → Prop} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'}
    (hs : s.AndAnd Q) (hs' : s'.AndAnd Q) : (s.aux16 s').AndAnd Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩

theorem zero_lt11 [DecidableEq ρ] [Nonempty ρ] {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_logRatio_zero : Tendsto (fun p : ℕ × ℕ => logRatio p.2) fn242 (𝓝 0) := by
  have h1 : Tendsto logRatio atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (zero_lt_one_and j).mono fun _ h => h.2)

theorem tendsto_eq_gt_one_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) fn242 atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem le144 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f structureImpImpFlat (𝓝 a)) (hg : Tendsto g structureImpImpFlat (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in fn242, f p ≤ g p + K * logRatio p.2 + K' / p.1) : a ≤ b := by
  have hU : (structureImpImpFlat : Filter (ℕ × ℕ)) ≤ fn242 := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_logRatio_zero.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendsto_eq_gt_one_atTop.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem eq141 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f structureImpImpFlat (𝓝 a)) (hg : Tendsto g structureImpImpFlat (𝓝 b))
    (h : ∀ᶠ p in fn242, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : ImpImpFintypeZero F I E)

theorem univ_eq2 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (BoolAbbrevFinset E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.eqGtAbsInlOne, Φ.zeroLtOne p hp, F.eq_halfPerimeter, halfPerimeter_eq_mul_range2, halfPerimeter_eq_mul_range2]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem one_le_and_le_of_exists_zero (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * logRatio p.2 :=
  (le_halfPerimeter_absInl_and hE).imp fun _ h p hp => Φ.zeroLtOne p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem eqEq_le_mul_logRatio (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (eqEq16 E) ≤ K * logRatio p.2 := by
  obtain ⟨n, e, he⟩ := zero_zero hE
  have : Nonempty (eqEq16 E) := ⟨⟨_, inl_false_mem_eqEq⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.eqGtAbsInlOne p _).trans (F.eq_halfPerimeter _)).trans_le (halfPerimeter_eqEq_eq_gt hE p.2 (he.zero_le29 _) he.le_last2)⟩

private theorem exp_div_add_mul {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h6 : 0 < G := hL.trans_le hG
  have h8 : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos h8, abs_of_pos h6, div_le_one h6]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log h8)
    rw [div_le_iff₀' h6]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have h9 : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left h6.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) h8.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem add_mul_sub_mul {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h6 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (exp_div_add_mul hL hG hK hb ht) (exp_div_add_mul hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) h6.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end CoreLib.Networks.NSAbsInlFalse
