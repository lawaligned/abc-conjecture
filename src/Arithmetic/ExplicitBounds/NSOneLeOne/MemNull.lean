import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq
import Arithmetic.ExplicitBounds.NSOneLeOne.RelSpanMapToLinearMapLe
import Arithmetic.ExplicitBounds.NSOneLeOne.MapFinEqFbarEq
import Arithmetic.ExplicitBounds.NSAddVerschiebungPow.CharZeroWittVector

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField

private theorem wtLE_le_wtLE {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : wtLE p (fun _ : ν => n) K ω γ ≤ wtLE p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem relSpan_le_relSpan (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : WittPt p κ (Alg K
        fun _ : ν => n)) : Arithmetic2.relSpan p K n k r ≤ Arithmetic2.relSpan p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (wtLE_le_wtLE (by exact_mod_cast hk)))

private theorem le_mulAdd (k : ℕ) : k ≤ mulAddOne10 k :=
  (Nat.le_self_pow two_ne_zero k).trans (pow_le_mulAdd k)

private theorem wtLE_fin_eq_gt (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (wtLE p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (finEqGtEqGt p K ι d n c).toLinearMap ≤
        wtLE p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [wtLE, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show wdeg p _ b = _ from hb).trans_le ha)
    (finEq_monomial_one_mem p K ι d n c ω a)

private theorem finEq_eq_gt_mul (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, finEqGtEqGt p K ι d n (fun q a => δ * w q a)
        (∏ i, inclOf p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • inclOf p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have h6 : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [finEq_inclOf_fin_eq, hφ]
  rw [← map_prod, h6, map_smul]

private theorem sum_fin_inverse_wittVector {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (h6 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (ModP.Fbar p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (ModP.Fbar p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (ModP.Fbar p)) = σ x := by
  have hu := ExplicitBounds2.NSAddVerschiebungPow.isUnit3 p (ModP.Fbar p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← h6, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem memNull {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (ModP.Fbar p))} (hT : Finrank_eqFinrankEq F d θ f Δ co)
    (h6 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (h8 : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (sumMem (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ModP.Fbar p)))
    (m2 : MemNullEqUnitFbar p n s (mulAddOne10 k) ρ'
      (fun q => τ q.1 + oneDivMul k) (fun j => γ j + oneDivMul k * k)
      (zeroLeEval co Nf z u) g (fun q => co (z q.1) q.2)) :
    MemNullEq p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (ModP.Fbar p) := fun q a =>
    Ring.inverse (Δ : WittVector p (ModP.Fbar p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ mulAddOne10 k := by exact_mod_cast le_mulAdd k
  have hδ : 0 ≤ oneDivMul k := by unfold oneDivMul; positivity
  have h9 := wtLE_fin_eq_gt p (K := ModP.Fbar p) (ι := ι) (n := n) c
  have hD : (wtLE p (fun _ : ι × Fin d => n) (ModP.Fbar p) 1 k).map
      (finEqGtEqGt p _ ι d n c).toLinearMap ≤
      wtLE p (fun _ : ι × Fin d => n) (ModP.Fbar p) 1 (mulAddOne10 k) :=
    (h9 (fun _ => 1) k).trans (wtLE_le_wtLE hk)
  have hB : ∀ j < s, (wtLE p (fun _ : ι × Fin d => n) (ModP.Fbar p) 1 k ⊓
      wtLE p (fun _ : ι × Fin d => n) (ModP.Fbar p) (fun q => τ q.1) (γ j)).map
        (finEqGtEqGt p _ ι d n c).toLinearMap ≤
      wtLE p (fun _ : ι × Fin d => n) (ModP.Fbar p) 1 (mulAddOne10 k) ⊓
        wtLE p (fun _ : ι × Fin d => n) (ModP.Fbar p) (fun q => τ q.1 + oneDivMul k)
          (γ j + oneDivMul k * k) := by
    intro j _
    have e := wtLE_eq_gt_one p (ModP.Fbar p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (h9 (fun _ => 1) k) (h9 τ (γ j))).trans e
  have h0 := (relSpan_map_toLinearMap_le p k (finEqGtEqGt p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (ModP.Fbar p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p) (l, q.2)) (ρ q.1))
    (fun i => aeval (genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p)) (ρ' i))
    (map_finEq_fbar_eq n k θ Δ ρ' ρ p σ hp h8 hrel)).trans
      (relSpan_le_relSpan p n (le_mulAdd k) _)
  have hN := prod_fin_sum_fin θ Nf p σ h6 hσ
  have hU : ∀ j < s, ∀ _ : Unit, finEqGtEqGt p _ ι d n c
      ((∏ i, inclOf p (fun _ : ι × Fin d => n) (ModP.Fbar p) (X (u j, i))) ^ g j) ∈
      Submodule.span (ModP.Fbar p) {inclOf p (fun _ : ι × Fin d => n) (ModP.Fbar p)
        (map (Int.castRingHom _) (zeroLeEval co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := finEq_eq_gt_mul p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have fn94 := m2 _ (null_map_toLinearMap_le p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have h10 : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (ModP.Fbar p) (ModP.Fbar p)) (c q.2 a) *
        intPt p (ModP.Fbar p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, intPt]
    exact sum_fin_inverse_wittVector hp hT.mul_eq_sum_mem (σ q.2) (z q.1)
  rw [← h10, ← fin_eq_gt_comp]
  exact fn94

end ExplicitBounds2.NSOneLeOne
