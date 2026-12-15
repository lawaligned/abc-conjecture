import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.WdegOneBotBotEq
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

namespace NSAevalEqGt

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def aevalEqGtAddOmit : Alg K dep →ₐ[K] MvPolynomial (VarT dep) (Alg K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem aevalEq_coeff_zero_eq (F : Alg K dep) : (aevalEqGtAddOmit F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [aevalEqGtAddOmit]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [aevalEqGtAddOmit]

theorem field_dep_eq_aevalEq {G : Alg K dep} (hG : G ∈ supported K {v : VarT dep | v.1.2 = 0}) :
    field42 p dep K G = aevalEqGtAddOmit G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : VarT dep | v.1.2 = 0} → VarT dep)).range by rwa [← supported_eq_range_rename])
  suffices e : (field42 p dep K).comp (rename Subtype.val) = aevalEqGtAddOmit.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, fn94⟩ := v
  have hv' : v.1.2 = 0 := fn94
  have hu := NSEq13.genPt_one_coeff_one_eq (p := p) (K := K) v
  have hu' := NSEq13.genPt_one_coeff_one_eq (p := p) (K := Alg K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, NSEq13.field_dep_eq_map, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', aevalEqGtAddOmit, aeval_X]

omit [Fact p.Prime] in
theorem aevalEq_monomial_one_coeff (β : Mon dep) :
    (∀ j, (aevalEqGtAddOmit (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧ (aevalEqGtAddOmit (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : Mon dep) (a : VarT dep),
      ((∀ j, (aevalEqGtAddOmit (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧ (aevalEqGtAddOmit (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (aevalEqGtAddOmit (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (aevalEqGtAddOmit (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (aevalEqGtAddOmit (monomial (γ + single a 1) (1 : K))).coeff j =
        (aevalEqGtAddOmit (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (aevalEqGtAddOmit (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, aevalEqGtAddOmit, aeval_X, ← aevalEqGtAddOmit, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (aevalEqGtAddOmit (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem mul_coeff_eq_coeff_mul_coeff_zero {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β = P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk h6
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) h6
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, fn94⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero fn94) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem pow_dvd3 [CharP K p] (i : ℕ) (b : Mon dep) (c : K) {k : Mon dep}
    (hk : k ∈ (aevalEqGtAddOmit (monomial (AuxPoly.up id (fun _ => p ^ i) b) c)).support) (v : VarT dep) :
    p ^ i ∣ k v := by
  let φK : Alg K dep →ₐ[K] Alg K dep := aeval fun v => X v ^ p ^ i
  let f3 : MvPolynomial (VarT dep) (Alg K dep) →ₐ[Alg K dep] MvPolynomial (VarT dep) (Alg K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : Alg K dep →ₐ[K] MvPolynomial (VarT dep) (Alg K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (AuxPoly.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (AuxPoly.monomial_eq_monomial (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : aevalEqGtAddOmit.comp φK = (f3.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, f3, χ, aeval_X, map_pow, aevalEqGtAddOmit, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := AuxPoly.aux115 (f := id) (e := fun _ => p ^ i) (φ := f3)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, AuxPoly.eq_mul Function.injective_id]
  exact dvd_mul_right _ _

def mapRangeModZero_mod (q : ℕ) (a : Mon dep) : Mon dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem mapRange_le (q : ℕ) (a : Mon dep) : mapRangeModZero_mod q a ≤ a := fun v => by
  simp only [mapRangeModZero_mod, mapRange_apply]
  exact Nat.mod_le _ _

theorem aevalEq_monomial_coeff_eq [Finite ι] [CharP K p] {m : ℕ} {β : Mon dep} (hβ : ∀ v, β v < p ^ m)
    (a : Mon dep) (c : K) :
    (aevalEqGtAddOmit (monomial a c)).coeff β =
      (aevalEqGtAddOmit (monomial (mapRangeModZero_mod (p ^ m) a) (1 : K))).coeff β * monomial (a - mapRangeModZero_mod (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := AuxPoly.eq155 (f := id) (e := fun _ => p ^ m) (b := a - mapRangeModZero_mod (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, mapRangeModZero_mod, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (mapRangeModZero_mod (p ^ m) a) (1 : K) * monomial (a - mapRangeModZero_mod (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (mapRange_le _ a), one_mul]
  rw [hm, map_mul, ← hb, mul_coeff_eq_coeff_mul_coeff_zero hβ _ _ fun k hk v => pow_dvd3 m b c hk v,
    aevalEq_coeff_zero_eq]

end NSAevalEqGt

open NSAevalEqGt in
theorem fn57 : Field2 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have h8 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have h9 : ∀ a ∈ G.support, ∀ w : VarT (constDep r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, x2, h10⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (mapRangeModZero_mod (p ^ m)))
  obtain ⟨a₀, ha₀, h11⟩ := Finset.mem_image.1 x2
  have h14 : ∀ v, β v < p ^ m := fun v => by
    rw [← h11]
    simp only [mapRangeModZero_mod, mapRange_apply]
    exact Nat.mod_lt _ h8
  have h15 : ∀ {a}, mapRangeModZero_mod (p ^ m) a = β → β ≤ a := fun h => h ▸ mapRange_le _ _
  set H := ∑ a ∈ G.support.filter (fun a => mapRangeModZero_mod (p ^ m) a = β), monomial (a - β) (G.coeff a) with h16
  have hD : D p K β G = H := by
    rw [eq_field_dep_coeff, field_dep_eq_aevalEq hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, h16, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [aevalEq_monomial_coeff_eq h14]
    split_ifs with h
    · rw [h, (aevalEq_monomial_one_coeff β).2, one_mul]
    · rw [by_contra fun h' => h ((h10 (Finset.mem_image_of_mem _ ha) ((aevalEq_monomial_one_coeff _).1 β h')).antisymm
        ((aevalEq_monomial_one_coeff _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, mapRangeModZero_mod (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have h17 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [h16, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha h6
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => h6 ?_)
        rw [← tsub_add_cancel_of_le (h15 (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (h15 h11)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, h11⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ constDep r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have h18 : ∀ l, inclOf p (constDep r (m + 1)) K (X l) =
      X (AuxPoly.bot_bot h0 l) ^ (fun l => p ^ (constDep r (m + 1) l - 1)) l := fun l => by
    rw [inclOf, aeval_X, ← AuxPoly.genPt_one_coeff_one_eq (p := p) (AuxPoly.bot_bot h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := AuxPoly.eq_and_mem_support h18 (R := H) fun b hb => by
    obtain ⟨a, ha, h19, rfl⟩ := hHs b hb
    refine AuxPoly.eq155 (fun l l' hl => congrArg (fun w : VarT (constDep r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, h9 a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← h19]
      simp only [constDep, Nat.add_sub_cancel, mapRangeModZero_mod, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have h20 : ∀ b ∈ H.support, wdeg p 1 b = γ - wdeg p 1 β := fun b hb => by
    obtain ⟨a, ha, h19, rfl⟩ := hHs b hb
    have e : wdeg p 1 a = wdeg p 1 (a - β) + wdeg p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (h15 h19)]
      exact map_add _ _ _
    have := mem_wtEq_dep_iff.1 hγ a ha
    linarith
  have h22 : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - wdeg p 1 β := fun a ha => by
    rw [← AuxPoly.wdeg_one_botBot_eq (p := p) h0]
    exact h20 _ (hsupp a ha)
  have h6 : h ≠ 0 := by
    rintro rfl
    exact h17 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 h6
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, h6, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have h24 : ∀ v ∈ β.support, v.1.2 = 0 := fun v fn94 => by_contra fun h =>
      Finsupp.mem_support_iff.1 fn94 (Nat.eq_zero_of_le_zero ((h15 h11 v).trans (h9 a₀ ha₀ v h).le))
    have arg18 : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * varWt p v) ≤ 1 := fun v fn94 => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (h14 v).le
      simp only [Pi.one_apply, one_mul, varWt, h24 v fn94, zero_add, pow_one, constDep]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v fn94 v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [h24 v (Finset.mem_coe.1 fn94), h24 v' (Finset.mem_coe.1 hv')]
    calc wdeg p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * varWt p v) := by
          rw [wdeg, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum arg18
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (h22 b (MvPolynomial.mem_support_iff.2 hb)).trans (h22 a₁ ha₁).symm
  · rw [h22 a₁ ha₁]
    linarith [AuxPoly.zero_le_wdeg_one2 (p := p) β]

end Arithmetic2.AuxPoly
