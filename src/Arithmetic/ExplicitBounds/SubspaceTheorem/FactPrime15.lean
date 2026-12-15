import Arithmetic.ExplicitBounds.SubspaceTheorem.CasesMotiveEq
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime11
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMapKappa10AddOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.DepMemWtLEOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.MemSpanProdPow
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section fn282
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem eq_zero_succ_pos_pow (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : Alg K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ restrictSupportAbsLeZeroSucc_pos p K m N s) (hγ : Q ∈ wtLE p _ K 1 γ) :
    ∃ Q' : Alg K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ wtLE p _ K 1 (γ - G) := by
  classical
  set v₀ : VarT fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : Mon fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have h14 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases fn94 : v = v₀
    · subst fn94
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ h14] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => fn94 h.symm)]
      exact Nat.zero_le _
  have h15 : wdeg p 1 s₀ = G := by
    simp only [s₀, wdeg, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, varWt]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [mem_wtLE_dep_iff]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (mem_wtLE_dep_iff.1 hγ) a ha
    rw [hsum, wdeg_add_eq_wdeg_add_wdeg, h15] at this
    linarith
end fn282


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem wtLE_one_le_wtLE {a b : ℝ} (h : a ≤ b) : wtLE p dep K 1 a ≤ wtLE p dep K 1 b :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun c hc => (mem_wtLE_dep_iff.1 hQ c hc).trans h

private theorem wtLE_dep_one_mul_wtLE_dep_one (a b : ℝ) : wtLE p dep K 1 a * wtLE p dep K 1 b ≤ wtLE p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_wtLE_dep_add hx hy

private theorem span_mul_wtLE_dep_one_mul_wtLE (v : Alg K dep) (J : Submodule K (Alg K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * wtLE p dep K 1 D ⊔ J * wtLE p dep K 1 D ≤
      Submodule.span K {v} * wtLE p dep K 1 D' ⊔ J * wtLE p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (wtLE_one_le_wtLE p h)) (mul_le_mul' le_rfl (wtLE_one_le_wtLE p h))

omit [Fact p.Prime] in
private theorem inclOf_eq_gt_add_one_eq_zeroSucc (m : ℕ) (l : ι) :
    inclOf p (fun _ : ι => m + 1) K (X l) = X (zeroSucc_posTheoremFactPrime m l) ^ p ^ m := by
  rw [inclOf, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem inclOf_eq_gt_add_one_mem_wtLE3 (m : ℕ) (l : ι) : inclOf p (fun _ : ι => m + 1) K (X
    l) ∈ wtLE p _ K 1 1 := by
  rw [inclOf_eq_gt_add_one_eq_zeroSucc, X_pow_eq_monomial, mem_wtLE_dep_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg_one_imp_single_zeroSucc_pow_eq]
end sub

section num
private theorem kappa5_add_one_mul (N q d t : ℕ) :
    (kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t * (1 + kappa20 N q t *
        kappa15 N q t) +
      kappa12 N q d t ≤ kappa12MulKappa13 N q d t := by
  unfold kappa12MulKappa13
  have hr : kappa5 N t + 1 ≤ kappa12 N q d t := by
    unfold kappa12
    nlinarith [Nat.zero_le ((4 * kappa10 N q t + 3) * (kappa10 N q t + 1) * (kappa5 N t + 1)), Nat.zero_le
        (kappa10
        N q t)]
  set T := kappa12 N q d t
  set x2 := kappa14 N q d t
  set logBoolDiv := kappa15 N q t
  set x := kappa20 N q t
  set e := kappa13 N q d t
  set B := T * (e + 1) + x2 + logBoolDiv + x + 4 with hB
  have h14 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : logBoolDiv + 1 ≤ B := by omega
  have h15 : x2 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have h16 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (kappa5 N t + 1) * (x2 + 1) ≤ B ^ 3 * (x2 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h14).trans h16)
  have h2 : (x + 1) * T * (1 + x * logBoolDiv) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * logBoolDiv ≤ (x + 1) * (logBoolDiv + 1) := by nlinarith
    have e2 : T * ((x + 1) * (logBoolDiv + 1)) ≤ B * (B * B) := Nat.mul_le_mul h14 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * logBoolDiv) ≤ (x + 1) * (T * ((x + 1) * (logBoolDiv + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h14.trans h16
  calc (kappa5 N t + 1) * (x2 + 1) + (x + 1) * T * (1 + x * logBoolDiv) + T
      ≤ B ^ 3 * (x2 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (x2 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h15
    _ = B ^ 4 := by ring

private theorem kappa14_le_kappa22 (N q d t u : ℕ) : kappa14 N q d t ≤ kappa22 N q d t u := by
  unfold kappa22
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_kappa22_2 (N q d t u : ℕ) : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)

private theorem kappaMul_le_kappa15 (N q t : ℕ) (g : FinImpFinAddOne N q (kappa5 N t)) : kappa9MulSumSubOne N q t g ≤ kappa15 N
    q t := by
  unfold kappa9MulSumSubOne kappa15
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * kappa5 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by simp
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = kappa9 N q t * N * kappa5 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem inclOf_finSub_fin_eq_gt2 :
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.eq12,
            i)) -
            inclOf p _ (ModP.Fbar p) (X (FinSubOne3.fn235, i)) *
              ∏ g : FinImpFinAddOne N q (kappa5 N t), inclOf p _ (ModP.Fbar p) (X (FinSubOne3.u g,
                  i)) ^ kappa9MulSumSubOne N q t g ∈
      relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) := by
  have h := factPrime127 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inl
      1))) i (one_le_kappa22_2 N q d t u)
  convert h using 1
  simp [absInlKappa13KappaMul, absInlEq28, map_sub, map_mul, map_prod, map_pow]

private theorem sum_inclOf_finSub_fin :
    (∑ g : FinImpFinAddOne N q (kappa5 N t), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (ModP.Fbar p)
        (X (FinSubOne3.A g, i)) * ∏ g' ∈ Finset.univ.erase g, inclOf p _ (ModP.Fbar p) (X (FinSubOne3.u g',
            i)) ^ kappa9MulSumSubOne N q t g') -
        C ((M : ModP.Fbar p) ^ kappa15 N q t) ∈
      relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) := by
  have h := factPrime127 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_kappa22_2 N q d t u)
  convert h using 1
  simp [absInlKappa13KappaMul, absInlEq28, prodMemErasePowDef, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem pow_mul_mem_span_pow_mul_wtLE (J : Submodule K (Alg K dep)) {φ' ψ' V : Alg K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (h14 : 0 ≤ D) (hφ : φ' ∈ wtLE p dep K 1 1) (hψ : ψ' ∈ wtLE p dep K 1 1) (hV : V ∈ wtLE p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : Alg K dep}
    (eqGt5 : Z ∈ Submodule.span K {V ^ T} * wtLE p dep K 1 D ⊔ J * wtLE p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * wtLE p dep K 1 (D + T * (1 + S)) ⊔
      J * wtLE p dep K 1 (D + T * (1 + S)) := by
  have h15 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h16 : ψ' ^ T ∈ wtLE p dep K 1 T := by simpa using pow_mem_wtLE_dep hψ T
  have h17 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ wtLE p dep K 1 (T * (1 +
      S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hφ j) (pow_mem_wtLE_dep (mul_mem_wtLE_dep_add hψ hV) (T - 1 - j))
    refine wtLE_one_le_wtLE p ?_ h1
    have h18 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * wtLE p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel h17
  have h19 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * wtLE p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * wtLE p dep K 1 D ⊔ J * wtLE p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * wtLE p dep K 1 (D + T * (1 + S)) ⊔ J * wtLE p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * wtLE p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * wtLE p dep K 1 (T * (1 + S))) * wtLE p dep K 1 D :=
            mul_le_mul' h19 le_rfl
        _ = Submodule.span K {φ' ^ T} * wtLE p dep K 1 D ⊔
              J * (wtLE p dep K 1 (T * (1 + S)) * wtLE p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (wtLE_one_le_wtLE p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (wtLE_dep_one_mul_wtLE_dep_one p _ _).trans (wtLE_one_le_wtLE p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * wtLE p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        wtLE p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * wtLE p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (wtLE_dep_one_mul_wtLE_dep_one p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h16
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (wtLE_one_le_wtLE p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) eqGt5)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)

private theorem fbar_mapFbar_eq_fbar (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t)) (a : Fin (N - 1) →
    WittVector p (ModP.Fbar p))
    (Q : Alg (ModP.Fbar p) fun _ : Fin N => kappa10 N q t + 1) :
    ev (ModP.Fbar p) _ (mapFbarFin p N q d t σ B M i g a) Q =
      ev (ModP.Fbar p) _ (casesMotiveEq p N q d t M i g a)
        (ev (ModP.Fbar p) _ (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i
              g.1)) Q)) := by
  rw [mapFbarFin]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← eq_map_ringHom, ← eq_map_ringHom]

private theorem fbar_fin_add_one (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    ev (ModP.Fbar p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (casesMotiveEq p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (kappa10 N q t)⟩) = X (zeroSucc_posTheoremFactPrime (kappa10 N q t) (FinSubOne3.u g, i)) := by
  refine (eq_one_coeff_one (K := ModP.Fbar p) (dep := fun _ : Fin (N + 1) => kappa10 N q t + 1) _ _).trans ?_
  simp [casesMotiveEq, genPt, zeroSucc_posTheoremFactPrime]

private theorem prod_mem_inclOf_finSub (i : Fin d) (s : Finset (FinImpFinAddOne N q (kappa5 N t))) :
    (∏ g ∈ s, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.u g, i)) ^
        kappa9MulSumSubOne N q t g) ∈ wtLE p _ (ModP.Fbar p) 1 (∑ g ∈ s, (kappa9MulSumSubOne N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE3 p (K := ModP.Fbar p) (ι := FinSubOne3 N q d (kappa5 N t) × Fin
        d) (kappa10 N q t)
      (FinSubOne3.fn235, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE3 p (K := ModP.Fbar p) (ι := FinSubOne3 N q d (kappa5 N t) × Fin d)
        (kappa10 N q t)
      (FinSubOne3.u g, i)) (kappa9MulSumSubOne N q t g)
    rw [mul_one] at h
    exact mul_mem_wtLE_dep_add h ih

private theorem fbar_sumMap_kappa10_add (h6 : FactPrimeField16) (hM : ¬ (p : ℤ) ∣ M)
    (h8 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => kappa10 N q t + 1) (γ : ℝ) (hP : P ∈ wtEq p _ _ 1 γ)
    (h9 : 0 ≤ γ) (hγ : γ ≤ kappa22 N q d t u)
    (h10 : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ModP.Fbar p) _ (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N e)
          (ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i
              f)) P) ∈
        restrictSupportAbsLeZeroSucc_pos p (ModP.Fbar p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)))
    (g : FinImpFinAddOne N q (kappa5 N t)) :
    ev (ModP.Fbar p) _ (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a) P ∈
      Submodule.span (ModP.Fbar p)
          {inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
              (FinSubOne3.u g, i)) ^
            (kappa9MulSumSubOne N q t g * kappa12 N q d t)} * wtLE p _ _ 1 ((kappa5 N t + 1) * (γ + 1)) ⊔
        relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) * wtLE p _ _ 1 ((kappa5 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  have h11 : P ∈ wtLE p _ (ModP.Fbar p) 1 γ := mem_wtLE_dep_iff.2 fun b hb => (mem_wtEq_dep_iff.1 hP b hb).le
  have hPx : ev (ModP.Fbar p) _ (sumMapFbar3 p N q d t (kappa10 N q t + 1) i
      a) P ∈ wtLE p _ (ModP.Fbar p) 1 γ := by
    have h := dep_mem_wtLE_one (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using sumMap_kappa10_add_one p N q d t i a j hl) h11
    simpa using h
  by_cases hG : kappa9MulSumSubOne N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (ModP.Fbar p) _ (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (wtLE_one_le_wtLE p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with h14
  have h15 : ∀ k, e k ≤ kappa5 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have h16 : kappa9MulSumSubOne N q t g = kappa9 N q t * ((∑ k, e k) - 1) - kappa8 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [h16, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have h17 : kappa8 N q ≤ kappa9 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [h16]; omega)
  have h18 : ((kappa9MulSumSubOne N q t g * kappa12 N q d t : ℕ) : ℝ) =
      (kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t := by
    rw [h16, Nat.cast_mul, Nat.cast_sub h17, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (ModP.Fbar p) _ (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a) P =
      ev (ModP.Fbar p) _ (mapFbarFin p N q d t σ B M i g a + mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (eq152 fun j => truncate_kappa10_add_one p N q d t σ B arg47 M M₀ n2 j₁ j₂ hM
        h8 i g a j) P
  have hsplit := add_sub_sum_mem (k := kappa22 N q d t u) P hP hγ hr0
    (mapFbarFin p N q d t σ B M i g a) (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a)
    (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) (sumMapFbar4 p N q d t σ B M i g a)
    (fun j l hl => mapFbar_coeff_mem_wtLE p N q d t σ B M i g a j hl)
    (fun j l hl => sumMap_coeff_mem_wtEq_finSub_kappa5_fin p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (ModP.Fbar p) _ (mapFbarFin p N q d t σ B M i g a +
    mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) P) (∑ I ∈ (field42 p _ (ModP.Fbar p) P).support
        with wdeg p 1 I < 1,
      ev (ModP.Fbar p) _ (mapFbarFin p N q d t σ B M i g a) (D p (ModP.Fbar p) I P) *
        ev (ModP.Fbar p) _ (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (wtLE_one_le_wtLE p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : wdeg p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
  have x2 := h6 p (ModP.Fbar p) N (kappa5 N t) (kappa10 N q t) 1 (mapInvDef p N q d σ B i g.1) e P _
    (mapInv_coeff_zero_ne3 (p := p) (N := N) (q := q) (d := d) σ B h8 i g.1) h15 (h10 g.1
        e he0 h15) I
    (by exact_mod_cast hI1.le)
  have e3 : ev (ModP.Fbar p) _ (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N e)
      (ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i g.1))
        (D p (ModP.Fbar p) I P)) ∈
      restrictSupportAbsLeZeroSucc_pos p (ModP.Fbar p) (kappa10 N q t) N ((kappa9MulSumSubOne N q t g * kappa12 N q d t : ℕ) : ℝ) := by
    rw [h18]
    convert x2 using 2
    push_cast
    ring
  have x3 := fin_eq_gt_add_one_genPt_fin (p := p) (N := N) (t := t) (kappa10 N q t) e h15 (mapInvDef p N q d
      σ B i g.1)
    (mem_wtLE_dep_iff.2 fun b hb => (mem_wtEq_dep_iff.1 (mem_wtEq_dep_sub I hP) b hb).le)
  obtain ⟨Q', hQ', x4⟩ := eq_zero_succ_pos_pow p (kappa10 N q t) N (kappa9MulSumSubOne N q t g *
      kappa12 N q d t)
    le_rfl e3 x3
  have hbase : ev (ModP.Fbar p) _ (mapFbarFin p N q d t σ B M i g a) (D p (ModP.Fbar p) I P) =
      inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.u
              g, i)) ^
              (kappa9MulSumSubOne N q t g * kappa12 N q d t) *
        ev (ModP.Fbar p) _ (casesMotiveEq p N q d t M i g a) Q' := by
    rw [fbar_mapFbar_eq_fbar, hQ', map_mul, map_pow, fbar_fin_add_one, inclOf_eq_gt_add_one_eq_zeroSucc, ← pow_mul]
  have h19 : ev (ModP.Fbar p) _ (casesMotiveEq p N q d t M i g a) Q' ∈
      wtLE p _ (ModP.Fbar p) 1 ((kappa5 N t + 1) * γ) := by
    have h := dep_mem_wtLE_one (fun _ : Fin (N + 1) => kappa10 N q t + 1)
      (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (casesMotiveEq p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using casesMotive_coeff_mem_wtLE p N q d t M i g a k hl) x4
    refine wtLE_one_le_wtLE p ?_ h
    have : (0 : ℝ) ≤ ((kappa9MulSumSubOne N q t g * kappa12 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h20 : ev (ModP.Fbar p) _ (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) (monomial I 1) ∈
      wtLE p _ (ModP.Fbar p) 1 (kappa5 N t + 1) := by
    have h22 : (monomial I (1 : ModP.Fbar p)) ∈ wtLE p (fun _ : Fin N => kappa10 N q t +
        1) (ModP.Fbar p) 1
        (wdeg p 1 I) := mem_wtLE_dep_iff.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := dep_mem_wtLE_one (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2
          j₁ j₂ i g a) hr0
      (fun j l hl => mapFbar_coeff_mem_wtLE_finSub_kappa5_fin p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j hl) h22
    exact wtLE_one_le_wtLE p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact wtLE_one_le_wtLE p (by nlinarith) (mul_mem_wtLE_dep_add h19 h20)
end type


section top

theorem factPrime123 : FactPrimeImpLe := by
  intro h6 N q d t u hN hd p _ hkp R _ σ B arg47 M M₀ n2 j₁ j₂ hM h8 i a P γ hP hγ h10
  classical
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, inclOfFbarPowKappa12Mul, map_zero, mul_zero]
    exact zero_mem _
  have h9 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_wtEq_dep_iff.1 hP b (mem_support_iff.2 hb)]
    exact zero_le36 (fun _ => zero_le_one) b
  have h14 : γ ≤ kappa22 N q d t u := hγ.trans (by exact_mod_cast kappa14_le_kappa22 N q d t u)
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  set J := relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
    (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) with tendstoAtTop
  set D : ℝ := ((kappa5 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (ModP.Fbar p) _ (sumMapFbar3 p N q d t (kappa10 N q t + 1) i
      a) P ∈ wtLE p _ (ModP.Fbar p) 1 D := by
    have h11 : P ∈ wtLE p _ (ModP.Fbar p) 1 γ := mem_wtLE_dep_iff.2 fun b hb => (mem_wtEq_dep_iff.1 hP b hb).le
    have h := dep_mem_wtLE_one (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using sumMap_kappa10_add_one p N q d t i a j hl) h11
    refine wtLE_one_le_wtLE p ?_ h
    nlinarith
  have hc : ((M : ModP.Fbar p) ^ kappa15 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (ModP.Fbar p) p M).1 h)
  have h4 := mem_span_prod_pow p J
    (fun g => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.u g, i)))
    (fun g => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.A g, i)))
    (kappa9MulSumSubOne N q t) (kappa12 N q d t) _ hc (fun g => inclOf_eq_gt_add_one_mem_wtLE3 p _ _) (fun g => inclOf_eq_gt_add_one_mem_wtLE3 p _ _)
    (sum_inclOf_finSub_fin p N q d t u σ B arg47 M M₀ n2 j₁ j₂ i) hPx
    (fun g => fbar_sumMap_kappa10_add p N q d t u σ B arg47 M M₀ n2 j₁ j₂ h6 hM h8 i a P γ hP h9
        h14 h10 g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : FinImpFinAddOne N q (kappa5 N t), (kappa9MulSumSubOne N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have h15 : (0 : ℝ) ≤ D + Fintype.card (FinImpFinAddOne N q (kappa5 N t)) * kappa12 N q d t *
      (1 + ∑ g : FinImpFinAddOne N q (kappa5 N t), (kappa9MulSumSubOne N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := pow_mul_mem_span_pow_mul_wtLE p J (kappa12 N q d t) hS0 h15 (inclOf_eq_gt_add_one_mem_wtLE3
      p _ _) (inclOf_eq_gt_add_one_mem_wtLE3 p _ _)
    (prod_mem_inclOf_finSub p N q d t i Finset.univ) (inclOf_finSub_fin_eq_gt2 p N q d t u σ B arg47 M M₀
        n2 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_mul_wtLE_dep_one_mul_wtLE p _ _ ?_ h5
  have hcard : (Fintype.card (FinImpFinAddOne N q (kappa5 N t)) : ℝ) = kappa20 N q t := by
    simp [FinImpFinAddOne, kappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have x2 : ∑ g : FinImpFinAddOne N q (kappa5 N t), (kappa9MulSumSubOne N q t g : ℝ) ≤ kappa20 N q t * kappa15 N q t := by
    calc ∑ g : FinImpFinAddOne N q (kappa5 N t), (kappa9MulSumSubOne N q t g : ℝ) ≤ ∑ _g : FinImpFinAddOne N q (kappa5 N t), (kappa15
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast kappaMul_le_kappa15 N q t g
      _ = kappa20 N q t * kappa15 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have h16 : (((kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t *
      (1 + kappa20 N q t * kappa15 N q t) + kappa12 N q d t : ℕ) : ℝ) ≤ kappa12MulKappa13 N q d t := by
    exact_mod_cast kappa5_add_one_mul N q d t
  push_cast at h16
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have h1 : ((kappa5 N t : ℝ) + 1) * (γ + 1) ≤ ((kappa5 N t : ℝ) + 1) * (kappa14 N q d t + 1) := by
    have : γ ≤ kappa14 N q d t := hγ
    nlinarith
  have h2 : (kappa20 N q t : ℝ) * kappa12 N q d t * (1 + ∑ g : FinImpFinAddOne N q (kappa5 N t), (kappa9MulSumSubOne N q t g
      : ℝ)) ≤
      kappa20 N q t * kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (kappa12 N q d t : ℝ) * (1 + ∑ g : FinImpFinAddOne N q (kappa5 N t), (kappa9MulSumSubOne N q t g : ℝ)) ≤
      kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds2.SubspaceTheorem2
