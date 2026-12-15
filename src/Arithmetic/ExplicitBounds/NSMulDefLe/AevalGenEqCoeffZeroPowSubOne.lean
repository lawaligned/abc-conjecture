import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq

noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Pred5

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem mem_wtLE_dep3 {Q : Alg K dep} {γ γ' : ℝ} (h : Q ∈ wtLE p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ wtLE p dep K 1 γ' :=
  (mem_wtLE_dep_iff (p := p)).2 fun a ha => ((mem_wtLE_dep_iff (p := p)).1 h a ha).trans hγ

private theorem one_alg_mem_wtLE : (1 : Alg K dep) ∈ wtLE p dep K 1 0 := by
  simpa using pow_mem_wtLE_dep (p := p) (ω := 1) (γ := 0) (Q := (0 : Alg K dep)) (zero_mem _) 0

private theorem mem_wtLE_one_mul_add_and_mem {S T C V : Alg K dep} (hS : S ∈ wtLE p dep K 1 1)
    (hT : T ∈ wtLE p dep K 1 1) (hC : C ∈ wtLE p dep K 1 1) (hV : V ∈ wtLE p dep K 1 1) (a G : ℕ) :
    ∃ α β : Alg K dep, α ∈ wtLE p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ wtLE p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ wtLE p dep K 1 2 := mem_wtLE_dep3 (mul_mem_wtLE_dep_add hS hT) (by norm_num)
  have h6 : C * V ∈ wtLE p dep K 1 2 := mem_wtLE_dep3 (mul_mem_wtLE_dep_add hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST h6
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, mem_wtLE_dep3 (pow_mem_wtLE_dep hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, mem_wtLE_dep3 (pow_mem_wtLE_dep hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G x2 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, x3, e₂⟩ := x2
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hS hα₁) ?_)
          (mem_wtLE_dep3 (mul_mem_wtLE_dep_add h6 hα₂) ?_),
        Submodule.add_mem _ (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hST hβ₁) ?_)
          (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hC x3) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem mem_wtLE_one_mul {B : Alg K dep} (hB : B ∈ wtLE p dep K 1 2) (N : ℕ) :
    ∃ γ : Alg K dep, γ ∈ wtLE p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ wtLE p dep K 1 2 :=
    Submodule.add_mem _ (mem_wtLE_dep3 one_alg_mem_wtLE (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_wtLE_dep3 hγ (by push_cast; linarith))
      (mem_wtLE_dep3 (pow_mem_wtLE_dep h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem mem_wtLE_one_mul2 {S T C V : Alg K dep} (hS : S ∈ wtLE p dep K 1 1)
    (hT : T ∈ wtLE p dep K 1 1) (hC : C ∈ wtLE p dep K 1 1) (hV : V ∈ wtLE p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : Alg K dep, α ∈ wtLE p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ wtLE p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ wtLE p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ wtLE p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hS hT) (by norm_num))
      (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hC hV) (by norm_num))) (mem_wtLE_dep3 one_alg_mem_wtLE (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := mem_wtLE_one_mul_add_and_mem hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := mem_wtLE_one_mul hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_wtLE_dep3 hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem aeval_genPt_eq_gt (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (genPt p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      inclOf p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (Alg K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Alg K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (inclOf p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Alg K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (genPt p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, inclOf]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem wdeg_one_single_pow {n : ℕ} (hn : 0 < n) (v : VarT fun _ : σ => n)
    (fn94 : v.1.2 = 0) : wdeg p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [wdeg, Finsupp.weight_single, Pi.one_apply, one_mul, varWt, fn94, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem pow_sub_one_alg [Nontrivial K] {n : ℕ} (v : VarT fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : Alg K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem pow_sub_one_alg_eq_gt_mem [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : VarT fun _ : σ => n) (fn94 : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : Alg K fun _ : σ => n) ∈ wtLE p (fun _ : σ => n) K 1 1 :=
  (mem_wtLE_dep_iff (p := p)).2 fun b hb => by
    rw [pow_sub_one_alg, Finset.mem_singleton] at hb
    rw [hb, wdeg_one_single_pow hn v fn94]

end Pred5

variable {ι κ φ : Type} {n s k : ℕ}

theorem aevalGen_eq_coeff_zero (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : FinSectionVariable κ φ s) :
    ((aevalGenPtEqGtFbar (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      inclOf p _ (ModP.Fbar p) (MvPolynomial.map (Int.castRingHom _)
        (absInlEqGtSumMem n k τ ρ u i)) :=
  aeval_genPt_eq_gt _ n _

theorem aevalGen_eq_coeff_zero_pow_sub_one (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : FinSectionVariable κ φ s) :
    ((aevalGenPtEqGtFbar (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      Arithmetic2.relSpan p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u) :=
          by
  let v : VarT fun _ : FinSectionVariable κ φ s => n := ⟨(i, 0), hn⟩
  have h6 := wdeg_one_single_pow (p := p) hn v rfl
  have hsupp := pow_sub_one_alg (p := p) (K := ModP.Fbar p) v
  have hk' : (1 : ℝ) ≤ mulPowDef k := by
    unfold mulPowDef
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(mem_wtGE_dep_iff (p := p)).2 ?_,
    (mem_wtLE_dep_iff (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, h6]
  · simpa [hsupp, h6] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, eq_one_coeff_one]
    rfl

theorem mem_wtLE_one_mul3 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : Alg (ModP.Fbar p) (fun _ : UnitFinAbbrev ι φ s => n),
      α ∈ wtLE p _ _ 1 (2 * (a + G)) ∧ β ∈ wtLE p _ _ 1 (2 * (a + G)) ∧
      γ ∈ wtLE p _ _ 1 (2 * (a + G)) ∧
      1 = inrInlPowSub p _ n hn ^ a * α + inclOf p _ _ (X (inrDefMulAdd j f 0)) ^ G * β +
        ((aevalGenPtEqGtFbar (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ModP.Fbar p)) p
  have : ExpChar (Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (genPt p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) l).coeff 0 =
      X (σ := VarT fun _ : UnitFinAbbrev ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [genPt, hn]
  let x : UnitFinAbbrev ι φ s → Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n :=
    fun l => (genPt p _ (ModP.Fbar p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ wtLE p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) 1 1 := fun l => by
    simp only [x, hc]
    exact pow_sub_one_alg_eq_gt_mem hn _ rfl
  have hB : ((aevalGenPtEqGtFbar (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (inrDefMulAdd j f 2) * x inrInlDef + x (inrDefMulAdd j f 3) * x (inrDefMulAdd j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (genPt p _ (ModP.Fbar p))
      (X (inrDefMulAdd j f 2) * X inrInlDef + X (inrDefMulAdd j f 3) * X (inrDefMulAdd j f 0) - 1 :
        MvPolynomial (UnitFinAbbrev ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : inrInlPowSub p _ n hn = x inrInlDef := by
    rw [show x inrInlDef = _ from congrArg (· ^ p ^ (n - 1)) (hc inrInlDef)]
    rfl
  have hV : inclOf p _ (ModP.Fbar p) (X (inrDefMulAdd j f 0)) = x (inrDefMulAdd j f 0) := by
    simp only [inclOf, aeval_X, x]
  rw [hV, hB, hT]
  exact mem_wtLE_one_mul2 (hx _) (hx _) (hx _) (hx _) a G

end ExplicitBounds2.NSMulDefLe
