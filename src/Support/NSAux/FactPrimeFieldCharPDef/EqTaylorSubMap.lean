module
public import Support.NSAux.EqCarrierEqAbsMem
public import Support.NSAux.FactPrimeFieldCharPDef.NatDegreeEqNatDegree
public import Support.NSAux.FactPrimeFieldCharPDef.ResultantNeZero
public import Support.NSAux.FactPrimeFieldCharPDef.Lemmas

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

namespace FactPrimeFieldCharPDef

theorem le_natDegree {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (fn55 y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeff_eq_zero_coeff, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem eq_taylor_sub_map {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : Struct6 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    fn55 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((fn55 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have h6 : y ∉ {v | rk v < l} := by simp [hy]
  have h8 : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((fn55 y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (fn55 y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h8, mvPolynomial_eq]
    · intro u
      by_cases huy : (u : σ) = y
      · have h9 : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, h9, mvPolynomial_eq3, eq164    h6 hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have h10 : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (fn94 : rk v < rk (u : σ)) => (lt_trans fn94 hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [mvPolynomial_eq2 huy, eq164 h6 h10]
  have := congrArg (fun f => f P') this
  simpa using this

end FactPrimeFieldCharPDef

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : Pred19 w N P) (h6 : Pred19 w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ Pred19 w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, Struct6 rk τ → MemSupportLe w s (τ P) → MemSupportLe w s (τ Q) → MemSupportLe w s' (τ R) := by
  classical
  have h8 : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        Pred19 w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, Struct6 rk τ → MemSupportLe w s (τ P) → MemSupportLe w s (τ Q) → MemSupportLe w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply h8
    refine supported_mono ?_ hPl
    intro v fn94
    simp only [Set.mem_ofPred_eq] at fn94 ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (FactPrimeFieldCharPDef.fn55 y P).natDegree = 0
  · apply h8
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := FactPrimeFieldCharPDef.le_natDegree u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := FactPrimeFieldCharPDef.natDegree_mul_le2 (y := y) hPN
  have x2 := FactPrimeFieldCharPDef.natDegree_mul_le2 (y := y) h6
  set F := FactPrimeFieldCharPDef.fn55 y P with hF
  set G := FactPrimeFieldCharPDef.fn55 y Q with hG
  have hsum := FactPrimeFieldCharPDef.zero_lt_sum_mem (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (FactPrimeFieldCharPDef.fn17 (k := k) y P) (FactPrimeFieldCharPDef.fn17 y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (FactPrimeFieldCharPDef.fn17 y).symm h1)
        (by simpa using map_dvd (FactPrimeFieldCharPDef.fn17 y).symm h2)
      simpa using hu.map (FactPrimeFieldCharPDef.fn17 y)
    have hP' : FactPrimeFieldCharPDef.fn17 (k := k) y P ≠ 0 :=
      fun h => hP ((FactPrimeFieldCharPDef.fn17 y).injective (h.trans (map_zero _).symm))
    have x3 := FactPrimeFieldCharPDef.resultant_ne_zero2 hP' hrel
    have h9 : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (FactPrimeFieldCharPDef.fn17 y P) (FactPrimeFieldCharPDef.fn17 y Q)) := by
      rw [hF, hG, FactPrimeFieldCharPDef.natDegree_eq_natDegree, FactPrimeFieldCharPDef.natDegree_eq_natDegree, FactPrimeFieldCharPDef.eq_map_rename_div, FactPrimeFieldCharPDef.eq_map_rename_div,
        Polynomial.resultant_map_map]
      rfl
    rw [h9]
    intro h0
    apply x3
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact FactPrimeFieldCharPDef.aux471 (supported k {v | rk v < l}).toSubring
      (fun i => FactPrimeFieldCharPDef.coeff_mem_supported_abs hrk hy hPl i) (fun i => FactPrimeFieldCharPDef.coeff_mem_supported_abs hrk hy hQl i) _ _
  ·
    exact FactPrimeFieldCharPDef.pred_add_mul_resultant (fun i => (FactPrimeFieldCharPDef.pred_sub_mul_coeff hPN i).mono (Nat.sub_le _ _))
      (fun i => (FactPrimeFieldCharPDef.pred_sub_mul_coeff h6 i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ x4 x5
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (FactPrimeFieldCharPDef.fn55 y (τ P)) (FactPrimeFieldCharPDef.fn55 y (τ Q)) F.natDegree G.natDegree := by
      rw [FactPrimeFieldCharPDef.eq_taylor_sub_map hrk hy hτ hPl, FactPrimeFieldCharPDef.eq_taylor_sub_map hrk hy hτ hQl, FactPrimeFieldCharPDef.resultant_taylor_eq_resultant _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact FactPrimeFieldCharPDef.memSupport_sum_mem_range (fun i => FactPrimeFieldCharPDef.memSupport_sub_mul_coeff x4 i) (fun i => FactPrimeFieldCharPDef.memSupport_sub_mul_coeff x5 i) _ _

end NSAux32
