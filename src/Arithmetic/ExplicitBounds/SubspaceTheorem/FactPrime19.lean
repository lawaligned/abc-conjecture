import Arithmetic.ExplicitBounds.SubspaceTheorem.MapFbarFinEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime12
import Arithmetic.ExplicitBounds.SubspaceTheorem.MapFbarCoeffMemWtLE
import Arithmetic.ExplicitBounds.SubspaceTheorem.DepMemWtLEOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.MemSpanProdPowMulWtLEDep

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem wtLE_one_le_wtLE {a b : ℝ} (h : a ≤ b) : wtLE p dep K 1 a ≤ wtLE p dep K 1 b :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun c hc => (mem_wtLE_dep_iff.1 hQ c hc).trans h

private theorem wtLE_dep_one_mul_wtLE_dep_one (a b : ℝ) : wtLE p dep K 1 a * wtLE p dep K 1 b ≤
    wtLE p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_wtLE_dep_add hx hy

private theorem span_mul_wtLE_dep_one_mul_wtLE (v : Alg K dep) (J : Submodule K (Alg K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * wtLE p dep K 1 D ⊔ J * wtLE p dep K 1 D ≤
      Submodule.span K {v} * wtLE p dep K 1 D' ⊔ J * wtLE p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (wtLE_one_le_wtLE p h)) (mul_le_mul' le_rfl (wtLE_one_le_wtLE p h))

private theorem inclOf_eq_gt_add_one_eq_zeroSucc (m : ℕ) (l : ι) :
    inclOf p (fun _ : ι => m + 1) K (X l) = X (zeroSucc_posTheoremFactPrime m l) ^ p ^ m := by
  rw [inclOf, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem inclOf_eq_gt_add_one_mem_wtLE3 (m : ℕ) (l : ι) :
    inclOf p (fun _ : ι => m + 1) K (X l) ∈ wtLE p _ K 1 1 := by
  rw [inclOf_eq_gt_add_one_eq_zeroSucc, X_pow_eq_monomial, mem_wtLE_dep_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg_one_imp_single_zeroSucc_pow_eq]
end sub

section num
private theorem mulAdd_add_one_mul_mulKappa_add_one (N q d t : ℕ) :
    (mulAddOne8 N q t + 1) * (mulKappa9Add N q d t + 1) + (mulDefMulMul N q t + 1) * mulMulAddAdd N q d
             t * (1 + mulDefMulMul N q t * kappa9MulMulAdd N q t) +
      mulMulAddAdd N q d t ≤ mulMulMulAdd N q d t := by
  unfold mulMulMulAdd
  have hr : mulAddOne8 N q t + 1 ≤ mulMulAddAdd N q d t := by
    unfold mulMulAddAdd
    nlinarith [Nat.zero_le ((4 * mulAddPowMul N q t + 3) * (mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1)),
        Nat.zero_le (mulAddPowMul N q t)]
  set T := mulMulAddAdd N q d t
  set x2 := mulKappa9Add N q d t
  set logBoolDiv := kappa9MulMulAdd N q t
  set x := mulDefMulMul N q t
  set e := field25 N q d t
  set B := T * (e + 1) + x2 + logBoolDiv + x + 4 with hB
  have h11 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : logBoolDiv + 1 ≤ B := by omega
  have h14 : x2 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have h15 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (mulAddOne8 N q t + 1) * (x2 + 1) ≤ B ^ 3 * (x2 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h11).trans h15)
  have h2 : (x + 1) * T * (1 + x * logBoolDiv) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * logBoolDiv ≤ (x + 1) * (logBoolDiv + 1) := by nlinarith
    have e2 : T * ((x + 1) * (logBoolDiv + 1)) ≤ B * (B * B) := Nat.mul_le_mul h11 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * logBoolDiv) ≤ (x + 1) * (T * ((x + 1) * (logBoolDiv + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h11.trans h15
  calc (mulAddOne8 N q t + 1) * (x2 + 1) + (x + 1) * T * (1 + x * logBoolDiv) + T
      ≤ B ^ 3 * (x2 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (x2 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h14
    _ = B ^ 4 := by ring

private theorem mulKappa_le_addMul (N q d t u : ℕ) : mulKappa9Add N q d t ≤ addMulAddAddMulAddAdd N q d t u := by
  unfold addMulAddAddMulAddAdd
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_addMul2 (N q d t u : ℕ) : 1 ≤ addMulAddAddMulAddAdd N q d t u := by
  unfold addMulAddAddMulAddAdd
  exact Nat.one_le_pow _ _ (by omega)

end num


def prodInclOfFbar (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
  ∏ k, inclOf p _ (ModP.Fbar p) (X (FinSubOneFinSub.u g k, i)) ^ mulAddSubMulAdd N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem inclOf_finSub_fin_eq_gt2 :
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.eq12, i)) -
            inclOf p _ (ModP.Fbar p) (X (FinSubOneFinSub.fn235, i)) *
              ∏ g, prodInclOfFbar p N q d t i g ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
  have h := factPrime133 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inl 1))) i
      (one_le_addMul2 N q d t u)
  convert h using 1
  simp [fieldKappaMulMulAdd, absInlEq29, prodFinPow, prodInclOfFbar, map_sub, map_mul, map_prod, map_pow]

private theorem sum_inclOf_finSub_fin :
    (∑ g : Fin q, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.A g, i)) * ∏ g' ∈ Finset.univ.erase g, prodInclOfFbar p N q d t i g') -
        C ((M : ModP.Fbar p) ^ kappa9MulMulAdd N q t) ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
  have h := factPrime133 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_addMul2 N q d t u)
  convert h using 1
  simp [fieldKappaMulMulAdd, absInlEq29, prodFinPow, prodInclOfFbar, prodMemEraseProdFinDef, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem pow_mul_mem_span_pow_mul_wtLE (J : Submodule K (Alg K dep)) {φ' ψ' V : Alg K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ wtLE p dep K 1 1) (hψ : ψ' ∈ wtLE p dep K 1 1) (hV : V ∈ wtLE p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : Alg K dep}
    (eqGt5 : Z ∈ Submodule.span K {V ^ T} * wtLE p dep K 1 D ⊔ J * wtLE p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * wtLE p dep K 1 (D + T * (1 + S)) ⊔
      J * wtLE p dep K 1 (D + T * (1 + S)) := by
  have h11 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h14 : ψ' ^ T ∈ wtLE p dep K 1 T := by simpa using pow_mem_wtLE_dep hψ T
  have h15 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ wtLE p dep K 1
      (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hφ j) (pow_mem_wtLE_dep (mul_mem_wtLE_dep_add hψ hV) (T - 1 - j))
    refine wtLE_one_le_wtLE p ?_ h1
    have h16 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * wtLE p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel h15
  have h17 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * wtLE p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * wtLE p dep K 1 D ⊔ J * wtLE p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * wtLE p dep K 1 (D + T * (1 + S)) ⊔ J * wtLE p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * wtLE p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * wtLE p dep K 1 (T * (1 + S))) * wtLE p dep K 1 D :=
            mul_le_mul' h17 le_rfl
        _ = Submodule.span K {φ' ^ T} * wtLE p dep K 1 D ⊔
              J * (wtLE p dep K 1 (T * (1 + S)) * wtLE p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (wtLE_one_le_wtLE p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (wtLE_dep_one_mul_wtLE_dep_one p _ _).trans (wtLE_one_le_wtLE p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * wtLE p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * wtLE p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * wtLE p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (wtLE_dep_one_mul_wtLE_dep_one p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h14
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (wtLE_one_le_wtLE p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) eqGt5)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)

private theorem fbar_mapFbar_eq_fbar_fin_eq_gt (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (Q : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) :
    ev (ModP.Fbar p) _ (mapFbarFin2 p N q d t σ B M i g a) Q =
      ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
          (fun k => genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t * sumMapFbar2 p N q d t M i g a k)
        (ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N (mapInvDefFactPrime p N q d σ B i g))
            Q) := by
  rw [mapFbarFin2]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← eq_map_ringHom]

private theorem prod_mem_wtLE_dep_sum_mem {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1}
    (h : ∀ x, f x ∈ wtLE p _ (ModP.Fbar p) 1 c) :
    ∏ x ∈ s, f x ∈ wtLE p _ (ModP.Fbar p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE3 p (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t)
        (FinSubOneFinSub.fn235, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact mul_mem_wtLE_dep_add (h g) ih

private theorem prodIncl_mem_wtLE_fbar (i : Fin d) (g : Fin q) :
    prodInclOfFbar p N q d t i g ∈ wtLE p _ (ModP.Fbar p) 1 (kappa9MulMulAdd N q t) := by
  refine wtLE_one_le_wtLE p ?_ (prod_mem_wtLE_dep_sum_mem p N q d t i _ fun k => pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE3 p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold kappa9MulMulAdd; ring)

private theorem fbar_sumMap_mulAdd_add (fn282 : FactPrimeField13) (h6 : FactPrimeField22) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (h8 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) (γ : ℝ) (hP : P ∈ wtEq p _ _ 1 γ)
    (h9 : 0 ≤ γ) (hγ : γ ≤ addMulAddAddMulAddAdd N q d t u)
    (h10 : ∀ f j, ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N
        (mapInvDefFactPrime p N q d σ B i f)) P ∈
      wtGE p _ _ (indWt {j}) (kappa9 N q t * mulMulAddAdd N q d t + 1)) (g : Fin q) :
    ev (ModP.Fbar p) _ (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P ∈
      Submodule.span (ModP.Fbar p) {prodInclOfFbar p N q d t i g ^ mulMulAddAdd N q d t} * wtLE p _ _ 1
          ((mulAddOne8 N q t + 1) * (γ + 1)) ⊔
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) * wtLE p _ _ 1
              ((mulAddOne8 N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  have hr0 : (0 : ℝ) ≤ (mulAddOne8 N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (mulAddOne8 N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (ModP.Fbar p) _ (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P =
      ev (ModP.Fbar p) _ (mapFbarFin2 p N q d t σ B M i g a + mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (eq152 fun j => truncate_mulAdd_add_one p N q d t σ B arg47 M M₀ n2 j₁ j₂ hM h8
        i g a j) P
  have hsplit := add_sub_sum_mem (k := addMulAddAddMulAddAdd N q d t u) P hP hγ hr0
    (mapFbarFin2 p N q d t σ B M i g a) (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a)
    (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) (sumMapFbarRingHomAlg p N q d t σ B M i g a)
    (fun j l hl => mapFbar_coeff_mem_wtLE_finSub_fin_eq p N q d t σ B M i g a j hl)
    (fun j l hl => sumMap_coeff_mem_wtEq p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (ModP.Fbar p) _ (mapFbarFin2 p N q d t σ B M i g a +
    mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) P)
        (∑ I ∈ (field42 p _ (ModP.Fbar p) P).support with wdeg p 1 I < 1,
      ev (ModP.Fbar p) _ (mapFbarFin2 p N q d t σ B M i g a) (D p (ModP.Fbar p) I P) *
        ev (ModP.Fbar p) _ (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (wtLE_one_le_wtLE p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : wdeg p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
  have h11 : mulAddPowMul N q t ≤ mulAddOne8 N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have x2 := dep_mem_wtLE_one (fun _ : Fin N => mulAddPowMul N q t + 1)
      (fun _ : Fin N => mulAddPowMul N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using sumMap_coeff_mem_wtLE p N (mapInvDefFactPrime p N q d σ B i g) k hl)
    (mem_wtLE_dep_iff.2 fun b hb => (mem_wtEq_dep_iff.1 (mem_wtEq_dep_sub I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', x3, hQ'⟩ := fn282 p (ModP.Fbar p) _ N _ _ (kappa9 N q t * mulMulAddAdd N q d t)
      (fun k => (FinSubOneFinSub.u g k, i)) _ _ _ h11
    (fun k l hl => sumMap_coeff_mem_wtLE_finSub_fin_eq p N q d t M i g a k hl) x2 fun k => by
      simpa using h6 p (ModP.Fbar p) N _ _ P _ 1
        (mapInv_coeff_zero_ne2 (p := p) (N := N) (q := q) (d := d) σ B h8 i g)
            (h10 g) I hI1.le k
  have hbase : ev (ModP.Fbar p) _ (mapFbarFin2 p N q d t σ B M i g a) (D p (ModP.Fbar p) I P) =
      prodInclOfFbar p N q d t i g ^ mulMulAddAdd N q d t * Q' := by
    rw [fbar_mapFbar_eq_fbar_fin_eq_gt, hQ', prodInclOfFbar, ← Finset.prod_pow]
    simp only [← pow_mul, mulAddSubMulAdd, mul_assoc]
  have h14 : ev (ModP.Fbar p) _ (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) (monomial I 1) ∈
      wtLE p _ (ModP.Fbar p) 1 (mulAddOne8 N q t + 1) := by
    have h15 : (monomial I (1 : ModP.Fbar p)) ∈ wtLE p (fun _ : Fin N => mulAddPowMul N q t + 1)
        (ModP.Fbar p) 1
        (wdeg p 1 I) := mem_wtLE_dep_iff.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := dep_mem_wtLE_one (fun _ : Fin N => mulAddPowMul N q t + 1)
      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) hr0
      (fun j l hl => mapFbar_coeff_mem_wtLE2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j hl) h15
    exact wtLE_one_le_wtLE p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact wtLE_one_le_wtLE p (by nlinarith) (mul_mem_wtLE_dep_add x3 h14)
end frame


section top

theorem factPrime136 : FactPrimeImpFactPrime := by
  intro fn282 h6 N q d t u hN hd p _ hkp R _ σ B arg47 M M₀ n2 j₁ j₂ hM h8 i a P γ hP hγ h10
  classical
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, inclOfFbarPow, map_zero, mul_zero]
    exact zero_mem _
  have h9 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_wtEq_dep_iff.1 hP b (mem_support_iff.2 hb)]
    exact zero_le36 (fun _ => zero_le_one) b
  have h11 : γ ≤ addMulAddAddMulAddAdd N q d t u := hγ.trans (by exact_mod_cast mulKappa_le_addMul N q d t u)
  have hr0 : (0 : ℝ) ≤ (mulAddOne8 N q t : ℝ) := Nat.cast_nonneg _
  set J := relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
    (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) with tendstoAtTop
  set D : ℝ := ((mulAddOne8 N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (ModP.Fbar p) _ (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P ∈ wtLE p _
      (ModP.Fbar p) 1 D := by
    have h14 : P ∈ wtLE p _ (ModP.Fbar p) 1 γ := mem_wtLE_dep_iff.2 fun b hb => (mem_wtEq_dep_iff.1 hP b hb).le
    have h := dep_mem_wtLE_one (fun _ : Fin N => mulAddPowMul N q t + 1)
      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
      (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using sumMap_mulAdd_add_one p N q d t i a j hl) h14
    refine wtLE_one_le_wtLE p ?_ h
    nlinarith
  have hc : ((M : ModP.Fbar p) ^ kappa9MulMulAdd N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (ModP.Fbar p) p M).1 h)
  have h4 := mem_span_prod_pow_mul_wtLE_dep p J (prodInclOfFbar p N q d t i)
    (fun g => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.A g, i)))
    (fun _ => kappa9MulMulAdd N q t) (mulMulAddAdd N q d t) _ hc (prodIncl_mem_wtLE_fbar p N q d t i) (fun g => inclOf_eq_gt_add_one_mem_wtLE3 p _ _)
    (sum_inclOf_finSub_fin p N q d t u σ B arg47 M M₀ n2 j₁ j₂ i) hPx
    (fun g => fbar_sumMap_mulAdd_add p N q d t u σ B arg47 M M₀ n2 j₁ j₂ fn282 h6
        (by omega) hM h8 i a P γ hP h9 h11 h10 g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * kappa9MulMulAdd N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h15 : (0 : ℝ) ≤ D + q * mulMulAddAdd N q d t * (1 + q * kappa9MulMulAdd N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := pow_mul_mem_span_pow_mul_wtLE p J (mulMulAddAdd N q d t) hS0 h15 (inclOf_eq_gt_add_one_mem_wtLE3 p _ _)
      (inclOf_eq_gt_add_one_mem_wtLE3 p _ _)
    (by simpa using prod_mem_wtLE_dep_sum_mem p N q d t i Finset.univ (prodIncl_mem_wtLE_fbar p N q d t i))
    (inclOf_finSub_fin_eq_gt2 p N q d t u σ B arg47 M M₀ n2 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_mul_wtLE_dep_one_mul_wtLE p _ _ ?_ h5
  have hq : (q : ℝ) ≤ mulDefMulMul N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have x2 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (kappa9MulMulAdd N q t))
  have h16 : (((mulAddOne8 N q t + 1) * (mulKappa9Add N q d t + 1) + (mulDefMulMul N q t + 1) * mulMulAddAdd N q d t *
      (1 + mulDefMulMul N q t * kappa9MulMulAdd N q t) + mulMulAddAdd N q d t : ℕ) : ℝ) ≤ mulMulMulAdd N q d t := by
    exact_mod_cast mulAdd_add_one_mul_mulKappa_add_one N q d t
  push_cast at h16
  rw [hD]
  have hT : (0 : ℝ) ≤ mulMulAddAdd N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ mulDefMulMul N q t := Nat.cast_nonneg _
  have h1 : ((mulAddOne8 N q t : ℝ) + 1) * (γ + 1) ≤ ((mulAddOne8 N q t : ℝ) + 1) * (mulKappa9Add N q d t + 1) := by
    have : γ ≤ mulKappa9Add N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * mulMulAddAdd N q d t * (1 + q * kappa9MulMulAdd N q t) ≤
      mulDefMulMul N q t * mulMulAddAdd N q d t * (1 + mulDefMulMul N q t * kappa9MulMulAdd N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (mulMulAddAdd N q d t : ℝ) * (1 + q * kappa9MulMulAdd N q t) ≤
      mulMulAddAdd N q d t * (1 + mulDefMulMul N q t * kappa9MulMulAdd N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
