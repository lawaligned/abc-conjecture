import Arithmetic.ExplicitBounds.RothTheorem.ElimDefFin

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem aevalFbar_eq_renameEq (hW : FactPrimeFintypeDecidableEqImp) {A : Alg (ModP.Fbar p) (defMapAlgebraFact n)} {t : ℝ}
    (hA : A ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (aevalGenPtFbar p n F) t) :
    ∃ E₀ ∈ wtGE p (defElimDefFin n) (ModP.Fbar p) (elimDefFin (eqDefPow 0 1) 1) t,
        aevalFbarUnitDef p n F E₀ = renameEqGtCastSuccOne p n A := by
  have h6 : (aevalFbarUnitDef p n F).comp (ev (ModP.Fbar p) (fun _ : Unit => n) fun _ => genPtFbarSome p n) =
      (renameEqGtCastSuccOne p n).comp
          (ev (ModP.Fbar p) (fun _ : Unit => n) fun _ => aevalGenPtFbar p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (aevalFbar_genPt_coeff_eq p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : VarT fun _ : Unit => n, (genPtFbarSome p n).coeff u.1.2 ∈
      wtEq p (defElimDefFin n) (ModP.Fbar p) (elimDefFin (eqDefPow 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * varWt p u) := by
    intro u
    have h := genPt_coeff_mem_wtEq (p := p) (n := n) hW 1 (w := elimDefFin (eqDefPow 0 1) 1)
        (by simp [elimDefFin, eqDefPow])
      (by simp [elimDefFin]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ wtEq _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (Alg (ModP.Fbar p) (defMapAlgebraFact n))
      ((wtGE p (fun _ : Unit => n) (ModP.Fbar p) 1 t).map
        (ev (ModP.Fbar p) (fun _ : Unit => n) fun _ => aevalGenPtFbar p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (ModP.Fbar p) (fun _ : Unit => n) (fun _ => genPtFbarSome p n) q,
      aeval_mem_wtGE (fun u => (genPtFbarSome p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun h6 q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : renameOneVariableDepEqGt p n a ∈ wtGE p (defElimDefFin n) (ModP.Fbar p) (elimDefFin
        (eqDefPow 0 1) 1) 0 :=
      mem_wtGE_dep_iff.2 fun b _ => zero_le36 (zero_le_elimDef (zero_le_eqDef le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := mul_mem_wtGE_dep h₀ h₁
    rw [zero_add] at h₂
    exact ⟨renameOneVariableDepEqGt p n a * E₁, h₂, by rw [map_mul, e₁, aevalFbar_renameOne_eq_renameEq,
        smul_eq_mul, map_mul]⟩

theorem mem_wtEq_defElim_fbar (hW : FactPrimeFintypeDecidableEqImp) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : Alg (ModP.Fbar p) (defMapAlgebraFact n)} {E t : ℝ} (h6 : A ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 E)
    (hA : A ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (aevalGenPtFbar p n F) t) :
    ∃ E₁, E₁ ∈ wtEq p (defElimDefFin n) (ModP.Fbar p) (elimDefFin (eqDefPow 1 d) d) E ∧
      E₁ ∈ wtGE p (defElimDefFin n) (ModP.Fbar p) (elimDefFin (eqDefPow 0 1) 1) t ∧
          aevalFbarUnitDef p n F E₁ = renameEqGtCastSuccOne p n A := by
  classical
  obtain ⟨E₀, x2, hψ⟩ := aevalFbar_eq_renameEq hW hA
  have h8 : ∀ v, fbarUnitEq p n F v ∈ wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p) (eqDefPow
      1 d)
      (elimDefFin (eqDefPow 1 d) d v.1.1 * varWt p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [fbarUnit_none_eq_aevalGen]
      have h := aevalGen_coeff_mem_wtEq (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [fbarUnit_some_eq]
      have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := ModP.Fbar p) (ω := eqDefPow 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have arg18 : ∀ (a : Mon (defElimDefFin n)) (x : ModP.Fbar p), aevalFbarUnitDef p n F (monomial a x) ∈
      wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p) (eqDefPow 1 d)
              (wdeg p (elimDefFin (eqDefPow 1 d) d) a) :=
    fun a x => aeval_monomial_mem_wtEq _ _ h8 a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => wdeg p (elimDefFin (eqDefPow 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ wdeg p (elimDefFin (eqDefPow 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : aevalFbarUnitDef p n F S₁ + aevalFbarUnitDef p n F S₂ = renameEqGtCastSuccOne p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : aevalFbarUnitDef p n F S₁ ∈ wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p) (eqDefPow 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : wdeg p (elimDefFin (eqDefPow 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact arg18 a _
  have h2 : ∀ b ∈ (aevalFbarUnitDef p n F S₂).support, wdeg p (eqDefPow 1 d) b ≠ E := by
    have hmem : aevalFbarUnitDef p n F S₂ ∈ restrictSupport
        (ModP.Fbar p) {b | wdeg p (eqDefPow 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ wdeg p (elimDefFin (eqDefPow 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show wdeg p (eqDefPow 1 d) b ≠ E
      rw [mem_wtEq_dep_iff.1 (arg18 a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have h9 : renameEqGtCastSuccOne p n A ∈ wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p)
      (eqDefPow 1 d) E :=
    rename_mem_wtEq (p := p) (K := ModP.Fbar p) (dep := fun _ : Fin 3 => n) (arg25 := defMapAlgebraFact n)
      (φ := Fin.castSucc) (ω := eqDefPow 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [eqDefPow, Fin.ext_iff]) h6
  have h3 : aevalFbarUnitDef p n F S₂ = renameEqGtCastSuccOne p n A - aevalFbarUnitDef p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : aevalFbarUnitDef p n F S₂ = 0 :=
    eq_zero52 (h3 ▸ Submodule.sub_mem _ h9 h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : wdeg p (elimDefFin (eqDefPow 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomial_dep_mem_wtEq_dep _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      mem_wtGE_dep (monomial_dep_mem_wtEq_dep _ a _) (mem_wtGE_dep_iff.1 x2 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem aevalFbar_monomial_mem_relSpan {k : ℕ} {E : ℝ} (a : Mon (defElimDefFin n)) (x : ModP.Fbar p)
    (h1 : 1 ≤ wdeg p (elimDefFin 0 1) a) (hk : wdeg p (elimDefFin 0 1) a ≤ k) (hE : wdeg p
        (elimDefFin 1 0) a ≤ E) :
    aevalFbarUnitDef p n F (monomial a x) ∈
      relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) * wtLE p (fun _ : Fin 3 => n)
          (ModP.Fbar p) 1 E := by
  have hrel : fbarUnitEq p n F =
      fun v => ev (ModP.Fbar p) (fun _ : Unit => n) (aevalGenPtFin p n F) (oneElimOne p n v)
          * oneElimOneEqGt p n v := rfl
  rw [aevalFbarUnitDef, hrel, aeval_eq_gt_mul_monomial_eq_aeval]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (ModP.Fbar p) (fun _ : Unit => n) (aevalGenPtFin p n F) (oneElimOne p n v))
        (monomial a (1 : ModP.Fbar p)) =
          ev (ModP.Fbar p) (fun _ : Unit => n) (aevalGenPtFin p n F)
              (aeval (oneElimOne p n) (monomial a (1 : ModP.Fbar p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, oneElimOne p n v ∈ wtEq p (fun _ : Unit => n) (ModP.Fbar p) 1
        (elimDefFin 0 1 v.1.1 * varWt p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := ModP.Fbar p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : Alg _ _) ∈ wtEq _ _ _ _ (0 * varWt p _)
        rw [zero_mul, ← C_1]
        exact alg_dep_mem_wtEq_dep_zero _ 1
    have hq := aeval_monomial_mem_wtEq (oneElimOne p n) (elimDefFin 0 1) hφ a (1 : ModP.Fbar p)
    have hmem : ev (ModP.Fbar p) (fun _ : Unit => n) (aevalGenPtFin p n F)
        (aeval (oneElimOne p n) (monomial a (1 : ModP.Fbar p))) ∈
        relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (ModP.Fbar p) (fun _ : Unit => n) (aevalGenPtFin p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨mem_wtGE_dep hq h1, mem_wtLE hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, oneElimOneEqGt p n v ∈ wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p) 1
      (elimDefFin 1 0 v.1.1 * varWt p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : Alg _ _) ∈ wtEq _ _ _ _ (0 * varWt p _)
        rw [zero_mul, ← C_1]
        exact alg_dep_mem_wtEq_dep_zero _ 1
      · have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := ModP.Fbar p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact mem_wtLE (aeval_monomial_mem_wtEq _ _ hx a x) hE

end lift

theorem factPrime104 (hW : FactPrimeFintypeDecidableEqImp) : FactPrimeMvPolynomialFinAlg := by
  intro p _ n d k t F A E κ lam s τ hn hF hA x2 x3 hκ isHomogeneousSubOne2 hs h0 x4 h1 x5 h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h6 : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ isHomogeneousSubOne2]
    refine ⟨renameEqGtCastSuccOne p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact mem_wtLE
        (rename_mem_wtEq (p := p) (K := ModP.Fbar p) (dep := fun _ : Fin 3 => n)
        (arg25 := defMapAlgebraFact n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) x2
    · have h8 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using x4
        · simpa using x5
      have hτ : A ∈ wtLE p (defMapAlgebraFact n) (ModP.Fbar p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        mem_wtLE_dep_iff.2 fun b hb => (wdeg_le_wdeg2 h8 b).trans_eq
            (by rw [wdeg_eq_gt_mul_eq_mul_wdeg, mem_wtEq_dep_iff.1 hA b hb])
      have hr := NSEq30.rename_oneVariable_mem_wtLE (p := p) (K := ModP.Fbar p) (dep := fun _ : Fin 3 => n)
        (arg9 := defMapAlgebraFact n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine mem_wtLE_dep3 hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, h6]
      ring
  · have h9 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h6 : 0 ≤ κ * lam := mul_nonneg hκ isHomogeneousSubOne2
    obtain ⟨E₁, x6, x7, hψ⟩ := mem_wtEq_defElim_fbar hW hF hA x3
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => wdeg p (elimDefFin 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ wdeg p (elimDefFin 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, pow3 p n a (some 0) + pow3 p n a (some
        1) + d * pow3 p n a (some 2) +
        d * pow3 p n a none = E ∧ (t : ℝ) ≤ pow3 p n a (some 2) + pow3 p n a none := by
      intro a ha
      have e1 := wdeg_elimDef_eq_zero (p := p) (n := n) (eqDefPow 1 d) d a
      have e2 := wdeg_elimDef_eq_zero (p := p) (n := n) (eqDefPow 0 1) 1 a
      rw [eqDef_zero_eq, eqDef_one_eq, eqDef_eq, mem_wtEq_dep_iff.1 x6 a ha] at e1
      rw [eqDef_zero_eq, eqDef_one_eq, eqDef_eq] at e2
      have ht := mem_wtGE_dep_iff.1 x7 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, wdeg p (elimDefFin 0
        1) a = pow3 p n a none := fun a => by rw [wdeg_elimDef_eq_zero]; simp
    have hxyz : ∀ a, wdeg p (elimDefFin 1 0) a = pow3 p n a (some 0) + pow3 p n a (some
        1) + pow3 p n a
        (some 2) :=
      fun a => by rw [wdeg_elimDef_eq_zero]; simp
    have h10 : ∀ a, wdeg p (elimDefFin 1 d) a =
        pow3 p n a (some 0) + pow3 p n a (some 1) + pow3 p n a (some
            2) + d * pow3 p n a none :=
      fun a => by rw [wdeg_elimDef_eq_zero]; simp
    have h11 : ∀ v, fbarUnitEq p n F v ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1
        (elimDefFin 1 d v.1.1 * varWt p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [fbarUnit_none_eq_aevalGen]
        have h := aevalGen_coeff_mem_wtEq (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine mem_wtLE_dep4 (fun l => ?_) (mem_wtLE h le_rfl)
        unfold eqDefPow
        split_ifs
        · simpa using h9
        · simp
      · rw [fbarUnit_some_eq]
        have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := ModP.Fbar p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact mem_wtLE h le_rfl
    have h14 : ∀ v, fbarUnitEq p n F v ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) τ
        (elimDefFin τ (d * (1 + s) * lam) v.1.1 * varWt p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [fbarUnit_none_eq_aevalGen]
        have h := aevalGen_coeff_mem_wtEq (p := p) hW hF hj
        have hs' : (aevalGenPtFin p n F ()).coeff j ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p)
            (fun l => (1 + s) * lam * eqDefPow 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          mem_wtLE_dep_iff.2 fun b hb => by rw [wdeg_eq_gt_mul_eq_mul_wdeg, mem_wtEq_dep_iff.1 h b hb]
        have h15 : ∀ l, τ l ≤ (1 + s) * lam * eqDefPow 1 d l := by
          intro l
          unfold eqDefPow
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using x4
            · simpa using x5
            · exact absurd rfl hl
        refine mem_wtLE_dep3 (mem_wtLE_dep4 h15 hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [fbarUnit_some_eq]
        have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := ModP.Fbar p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact mem_wtLE h le_rfl
    refine ⟨aevalFbarUnitDef p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have h16 := (hT a (Finset.mem_filter.1 ha).1).1
      refine mem_wtLE_dep3 (aeval_monomial_mem_wtLE _ _ h11 a _) ?_
      rw [h10]
      nlinarith [zero_le_pow p n a (some 0), zero_le_pow p n a (some 1), zero_le_pow p
          n a (some 2),
        zero_le_pow p n a none, mul_nonneg (sub_nonneg.2 h9) (zero_le_pow p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨x8, h17⟩ := Finset.mem_filter.1 ha
      obtain ⟨h16, ht'⟩ := hT a x8
      have h18 : pow3 p n a none < 1 := by rw [← hg]; exact h17
      have x9 := zero_le_pow p n a (some 0)
      have x10 := zero_le_pow p n a (some 1)
      have x11 := zero_le_pow p n a (some 2)
      have x12 := zero_le_pow p n a none
      refine mem_wtLE_dep3 (aeval_monomial_mem_wtLE _ _ h14 a _) ?_
      rw [wdeg_elimDef_eq_zero, ← h16]
      nlinarith [mul_le_mul_of_nonneg_right x4 x9, mul_le_mul_of_nonneg_right x5 x10,
        mul_le_mul_of_nonneg_right h2' x11,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ pow3 p n a (some 2) by linarith) h6]
    · have e : renameEqGtCastSuccOne p n A - aevalFbarUnitDef p n F L = aevalFbarUnitDef p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨x8, h17⟩ := Finset.mem_filter.1 ha
      obtain ⟨h16, _⟩ := hT a x8
      have h18 : 1 ≤ pow3 p n a none := by rw [← hg]; exact not_lt.1 h17
      have x9 := zero_le_pow p n a (some 0)
      have x10 := zero_le_pow p n a (some 1)
      have x11 := zero_le_pow p n a (some 2)
      have h19 : 0 ≤ (d : ℝ) * pow3 p n a (some 2) := mul_nonneg (by positivity) x11
      have h20 : pow3 p n a none ≤ d * pow3 p n a none := le_mul_of_one_le_left (by
          linarith) h9
      have h22 : pow3 p n a (some 2) ≤ d * pow3 p n a (some
          2) := le_mul_of_one_le_left x11 h9
      exact aevalFbar_monomial_mem_relSpan a _ (by rw [hg]; exact h18) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end ExplicitBounds2.RothTheorem2
