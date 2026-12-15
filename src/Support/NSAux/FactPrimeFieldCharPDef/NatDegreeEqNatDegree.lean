module
public import Support.NSAux.EqCarrierEqAbsMem

@[expose] public section

noncomputable section
namespace NSAux32
namespace FactPrimeFieldCharPDef
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def fn17 (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def fn55 (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (fn17 y).toRingEquiv.toRingHom

theorem eq_map_rename_div (y : σ) (P : MvPolynomial σ k) :
    fn55 y P = (fn17 y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem mvPolynomial_eq3 (y : σ) : fn55 y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [eq_map_rename_div, fn17]

theorem mvPolynomial_eq2 {y u : σ} (h : u ≠ y) : fn55 y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [eq_map_rename_div, fn17, Equiv.optionSubtypeNe_symm_of_ne h]

theorem mvPolynomial_eq (y : σ) (a : k) : fn55 y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [eq_map_rename_div, fn17]

theorem coeff_eq_zero_coeff (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((fn55 y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [eq_map_rename_div, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with h6
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [fn17, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [h6, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem eq_zero_and_add {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((fn55 y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_eq_zero_coeff] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem weight_add_single_eq (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem pred_sub_mul_coeff {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : Pred19 w N P) (i : ℕ) :
    Pred19 w (N - i * w y) ((fn55 y P).coeff i) := by
  intro b hb
  have h1 := h _ (eq_zero_and_add hb).2
  rw [weight_add_single_eq] at h1
  omega

theorem memSupport_sub_mul_coeff {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : MemSupportLe w s P) (i : ℕ) :
    MemSupportLe w (s - i * w y) ((fn55 y P).coeff i) := by
  intro b hb
  have h1 := h _ (eq_zero_and_add hb).2
  rw [weight_add_single_eq] at h1
  omega

theorem natDegree_mul_le2 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : Pred19 w N P) :
    (fn55 y P).natDegree * w y ≤ N := by
  by_cases h0 : fn55 y P = 0
  · simp [h0]
  have hl : (fn55 y P).coeff (fn55 y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (eq_zero_and_add hb).2
  rw [weight_add_single_eq] at h1
  omega

theorem coeff_mem_supported_abs {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (fn55 y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, h6⟩ := hu
  obtain ⟨hby, hb2⟩ := eq_zero_and_add hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp h6) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at h6 ⊢
    simp [Ne.symm huy, h6]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem eq164 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : fn55 y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (fn55 y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [mvPolynomial_eq]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [mvPolynomial_eq2 hu]
  exact congrArg (fun f => f c') this

theorem natDegree_eq_natDegree (y : σ) (P : MvPolynomial σ k) :
    (fn55 y P).natDegree = (fn17 y P).natDegree := by
  rw [eq_map_rename_div]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end FactPrimeFieldCharPDef
end NSAux32
