import Arithmetic.AuxPoly.WdegOneLe

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

private def eqOneSubOneEq (r m : ℕ) :
    ({v : VarT (constDep r (m + 1)) | v.1.2 = 0}ᶜ : Set (VarT (constDep r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [constDep] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [constDep]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, fn94⟩ := v
    have h₂ : j ≠ 0 := fn94
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem varT_constDep_add_one (r m : ℕ) :
    ({v : VarT (constDep r (m + 1)) | v.1.2 = 0}ᶜ : Set (VarT (constDep r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (eqOneSubOneEq r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem memVar_varT_constDep_add (r m : ℕ) : MemVarTConstDep {v : VarT (constDep r (m + 1)) | v.1.2 = 0} := by
  intro v fn94 u _ hu
  simp only [Set.mem_ofPred_eq] at fn94 ⊢
  omega

private theorem memVar {r m : ℕ} {S : Set (VarT (constDep r (m + 1)))} (hS : MemVarTConstDep S) {y : VarT (constDep r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : VarT (constDep r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : MemVarTConstDep (S \ {y}) := by
  intro v fn94 u hu₁ hu₂
  refine ⟨hS v fn94.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨fn94.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact fn94.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem existsMem_spanAbs_add_mul (h6 : FactPrimeField32) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : Alg K (constDep r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ wtLE p _ K 1 γ) (hδ : 0 < δ)
    (h8 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (VarT (constDep r (m + 1)))) (c : ℝ), MemVarTConstDep S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → ExistsMemNe (spanAbsExistsMonDep p c Q) S →
      ExistsMemNe (spanAbsExistsMonDep p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ x2
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using x2
  | succ n ih =>
    intro S c hS hsub hn hc x2
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have h9 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr h9)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h10 : ∀ v ∈ S \ {v : VarT (constDep r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v fn94 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr fn94)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have x3 := h6 p K r m S y Q c γ δ e hS hy0 hγ hδ h8 he hpk x2
    have x4 := Set.ncard_add_ncard_compl S
    have x5 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h11 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (memVar hS hy0 h10)
      (fun v fn94 => ⟨hsub fn94, by rintro rfl; exact hy0 fn94⟩) hn' (by omega) x3
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem factPrime124 : FactPrimeImpFactPrime7 := by
  intro x3 h6 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h8 he hp
  have hstart : ExistsMemNe (spanAbsExistsMonDep p 0 Q) (Set.univ : Set (VarT (constDep r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [wdeg], by rw [zero_eq8]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have x2 := existsMem_spanAbs_add_mul h6 p K r m Q γ δ e hγ hδ h8 he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, varT_constDep_add_one]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, h9⟩ :=
    x3 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (memVar_varT_constDep_add r m) hγ hδ h8 he x2
  rw [varT_constDep_add_one] at h9
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, h9⟩

end Arithmetic2.AuxPoly
