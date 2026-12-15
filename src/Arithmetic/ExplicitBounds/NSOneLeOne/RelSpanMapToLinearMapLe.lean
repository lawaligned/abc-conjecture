import Arithmetic.ExplicitBounds.NSOneLeOne.FinEqMonomialOneMem

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

private theorem wdeg_eq_gt_add_eq_wdeg_add (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : Mon dep) :
    wdeg p (fun l => τ l + δ) a = wdeg p τ a + δ * wdeg p 1 a := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem eq152 {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : WittPt p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem comp_eq_gt_eq {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : WittPt p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem finEq_mem_wtGE_fin (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : Alg K (fun _ : κ × Fin d => n)}
    (hP : P ∈ wtGE p (fun _ : κ × Fin d => n) K 1 1 ⊓ wtLE p (fun _ : κ × Fin d => n) K 1 k) :
    finEqGtEqGt p K κ d n e P ∈
      wtGE p (fun _ : κ × Fin d => n) K 1 1 ⊓ wtLE p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := finEq_monomial_one_mem p K κ d n e (fun _ => 1) a
  rw [wtEq, mem_restrictSupport_iff] at hd
  have h6 : ∀ b ∈ (finEqGtEqGt p K κ d n e (monomial a 1)).support,
      wdeg p (1 : κ × Fin d → ℝ) b = wdeg p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ wdeg p 1 b
    exact (h6 b hb).ge.trans' (h1 ha)
  · change wdeg p 1 b ≤ k
    exact (h6 b hb).le.trans (h2 ha)

theorem null_map_toLinearMap_le (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : Alg K (fun _ : ν => n) →ₐ[K] Alg K (fun _ : ν => n)}
    {r : WittPt p κ (Alg K fun _ : ν => n)} {r' : WittPt p κ' (Alg K fun _ : ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → Alg K fun _ : ν => n}
    (hD : (wtLE p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ wtLE p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (wtLE p (fun _ : ν => n) K 1 k ⊓ wtLE p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ wtLE p (fun _ : ν => n) K 1 k' ⊓ wtLE p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (Arithmetic2.relSpan p K n k r).map ψ.toLinearMap ≤ Arithmetic2.relSpan p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (Arithmetic2.null p K n k r τ γ U s).map ψ.toLinearMap ≤ Arithmetic2.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (Arithmetic2.null p K n k r τ γ U j).map ψ.toLinearMap ≤ Arithmetic2.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [Arithmetic2.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [Arithmetic2.null, Arithmetic2.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have h6 : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup h6 h0) ih) hD

theorem wtLE_eq_gt_one (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    wtLE p (fun _ : ν => n) K 1 k ⊓ wtLE p (fun _ : ν => n) K τ γ ≤
      wtLE p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [mem_wtLE_dep_iff] at h1 h2 ⊢
  intro a ha
  rw [wdeg_eq_gt_add_eq_wdeg_add]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem relSpan_map_toLinearMap_le (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : Alg K (fun _ : ν => n) →ₐ[K] Alg K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : WittPt p (κ × Fin d) (Alg K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* Alg K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (Arithmetic2.relSpan p K n k r).map ψ.toLinearMap ≤ Arithmetic2.relSpan p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨finEqGtEqGt p K κ d n e P, finEq_mem_wtGE_fin p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, fin_eq_gt_comp, ← AlgHom.comp_apply, comp_eq_gt_eq]
  refine DFunLike.congr_fun (eq152 n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end ExplicitBounds2.NSOneLeOne
