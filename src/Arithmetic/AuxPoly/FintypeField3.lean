import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq
import Arithmetic.CoreLib.JetTheory.SpanAbsLeSpanAbs

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

private theorem weight_eq_weight_eq {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem weight_mapDomain_eq_eq {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem weight_varT_constDep_add_one_eq_gt {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : Mon (constDep r (m + 1))) :
    ((weight (fun v : VarT (constDep r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * wdeg p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, wdeg_add_eq_wdeg_add_wdeg, mul_add]
  | single v k =>
    have fn94 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, AuxPoly.wdeg_single_eq_mul_one_mul_varWt, varWt, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at fn94 ⊢
    rw [← Nat.add_sub_cancel' fn94, pow_add]
    field_simp

theorem fintypeField2 : FintypeFieldImpFactPrime := by
  intro x2 hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ x3 he x4
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h6 : 0 < p ^ m := pow_pos hp0 m
  have h8 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast h6
  set w : VarT (constDep r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ VarT (constDep r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (Alg K (constDep r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : Mon (constDep r (m + 1)) | wdeg p 1 I ≤ c})
  have h9 : ∀ Q' ∈ U, Q' ∈ spanAbsExistsMonDep p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (spanAbsExistsMonDep p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact AuxPoly.mem34 hI Q) hQ'
  have h10 : ∀ Q' ∈ U, Q' ∈ wtLE p (constDep r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := wtLE p (constDep r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : wdeg p 1 a ≤ γ - wdeg p 1 I := mem_wtLE_dep_sub I hQ ha
      show wdeg p 1 a ≤ γ
      linarith [AuxPoly.zero_le_wdeg_one2 (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : ShiftStructMem w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((mon_dep_abs_wdeg (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : wdeg p 1 a ≤ γ := h10 Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weight_varT_constDep_add_one_eq_gt, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h8.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) h6
    · have fn94 : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel fn94]
    · obtain ⟨R, hR, h11, hRS⟩ := x4
      refine ⟨R, ?_, h11, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le x3) h6
  have tendstoAtTop : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ spanAbsExistsMonDep p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine AuxPoly.spanAbs_le_spanAbs3 ?_ Q (mem_spanAbs_add_wdeg_one (h9 Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_mapDomain_eq_eq w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weight_varT_constDep_add_one_eq_gt, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h8]
  obtain ⟨R, h11, hRS, h14, h15⟩ :=
    x2 (VarT (constDep r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (spanAbsExistsMonDep p (c + δ) Q) hfd hlt tendstoAtTop
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h16 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with h17
  have hT : 0 < T := by
    rw [h17]
    exact_mod_cast Nat.mul_pos hδ h6
  have h18 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, h17, hwr, ← weight_eq_weight_eq, Nat.cast_le]
  have hfin : A.Finite := h18 ▸ imp_abs_weight_le_finite h16 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => h18 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h19 := pow_card_div_card h16 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h16 v
  have x5 : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have h20 : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [h17]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h19
    exact h19.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have h22 : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [x5]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) h20 k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, h11, by rwa [hrange] at hRS, h14, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h15 a ha
  rw [weight_varT_constDep_add_one_eq_gt, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show wdeg p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h8
  calc (p : ℝ) ^ m * wdeg p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left h22 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end Arithmetic2.AuxPoly
