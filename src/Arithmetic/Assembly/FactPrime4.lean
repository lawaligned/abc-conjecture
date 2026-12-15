import Arithmetic.Assembly.FactPrimeFintype

open MvPolynomial

namespace Arithmetic2.Assembly

open CoreLib.JetTheory.Jet
open CoreLib.JetTheory.TransferProp (Fpbar)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem one_div_pow_le {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : VarT dep) :
    1 / (p : ℝ) ^ n ≤ varWt p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [varWt]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem one_div_pow_le_wdeg_one {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : Mon dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ wdeg p 1 a := by
  obtain ⟨v, fn94⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : wdeg p 1 a = ∑ u ∈ a.support, (a u : ℝ) * varWt p u := by
    simp [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fn94)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ varWt p v := one_div_pow_le hn v
    _ ≤ (a v : ℝ) * varWt p v := le_mul_of_one_le_left (zero_lt_varWt v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * varWt p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * varWt p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (zero_lt_varWt u).le) (Finsupp.mem_support_iff.2 fn94)

variable {K : Type} [Field K]

private theorem translate_dep_mem_wtLE [Finite ι] (y : WittPt p ι K) {Q : Alg K dep} {γ : ℝ}
    (h : Q ∈ wtLE p dep K 1 γ) : translate dep K y Q ∈ wtLE p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine mem_wtLE_dep_iff.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ wtLT p dep K 1 (γ + ε) :=
    mem_wtLT_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact mem_wtLT_dep_iff.1 (translate_dep_mem_wtLT (fun _ => zero_le_one) y hQ) a ha

private theorem translate_dep_translate_dep (y : WittPt p ι K) (Q : Alg K dep) : translate dep K y (translate dep K (-y) Q) = Q := by
  rw [← translate_dep_add_eq, add_neg_cancel, translate_dep_zero_wittPt, AlgHom.id_apply]

private theorem mem_wtGT_dep_one {Q : Alg K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ wtGE p dep K 1 γ) : Q ∈ wtGT p dep K 1 θ :=
  mem_wtGT_dep_iff.2 fun a ha => hθ.trans_le (mem_wtGE_dep_iff.1 h a ha)

private theorem mem_wtGE_dep_zero (Q : Alg K dep) : Q ∈ wtGE p dep K 1 0 :=
  mem_wtGE_dep_iff.2 fun a _ => zero_le36 (fun _ => zero_le_one) a

theorem factPrime113 : FactPrimeFintype9 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have h6 : indWt (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indWt]
  rw [h6]
  generalize intPt p (Fpbar p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = translate dep (Fpbar p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = translate dep (Fpbar p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (Fpbar p) dep y F := by
    rw [hF', constantCoeff_eq, translate_dep_coeff_eq, zero_eq8, Module.End.one_apply]
  generalize ev (Fpbar p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : Alg (Fpbar p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, x2⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := x2 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have h8 : u ∈ wtGE p dep (Fpbar p) 1 δ := mem_wtGE_dep_iff.2 fun a ha => x2 ▸ one_div_pow_le_wdeg_one hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨h9, x3⟩ : ∃ h9 : Alg (Fpbar p) dep, h9 = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : Alg (Fpbar p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have h10 : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * h9 = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * h10 +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * x3
  obtain ⟨H', h11⟩ : ∃ H' : Alg (Fpbar p) dep,
      H' = ∑ a ∈ h9.support.filter (fun a => wdeg p 1 a ≤ x), monomial a (h9.coeff a) := ⟨_, rfl⟩
  obtain ⟨Pred41, h14⟩ : ∃ Pred41 : Alg (Fpbar p) dep,
      Pred41 = ∑ a ∈ h9.support.filter (fun a => ¬wdeg p 1 a ≤ x), monomial a (h9.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : h9 = H' + Pred41 := by
    rw [h11, h14, Finset.sum_filter_add_sum_filter_not]
    exact h9.as_sum
  have h15 : H' ∈ wtLE p dep (Fpbar p) 1 x := h11 ▸ Submodule.sum_mem _ fun a ha =>
    mem_wtLE_dep_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have h16 : Pred41 ∈ wtGT p dep (Fpbar p) 1 x := h14 ▸ Submodule.sum_mem _ fun a ha =>
    mem_wtGT_dep_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + Pred41 * F' := by
    linear_combination (-1 : Alg (Fpbar p) dep) * key + F' * hsplit
  refine ⟨translate dep (Fpbar p) (-y) H', translate_dep_mem_wtLE (-y) h15, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, translate_dep_translate_dep, ← hF', ← hG', e]
  refine Submodule.add_mem _ (mem_wtGT_dep_one (hxk.trans_eq (add_zero _).symm)
    (mul_mem_wtGE_dep (pow_mem_wtGE_dep h8 k) (mem_wtGE_dep_zero G'))) ?_
  simpa using mul_mem_wtGT_dep h16 (mem_wtGE_dep_zero F')

end Arithmetic2.Assembly
