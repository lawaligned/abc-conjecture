import Arithmetic.ExplicitBounds.SubspaceTheorem.ProdMemEraseInclOf2
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime6
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

variable {p : ℕ} [Fact p.Prime]
section Sec41
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem fbar_fin_eq_gt_add_one (hL : FactPrimeFieldFintypeImp) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    {P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1} {γ : ℝ}
    (hP : P ∈ wtLE p _ (ModP.Fbar p) 1 γ) :
    ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P ∈
      wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 γ := by
  have h := dep_mem_wtLE_one (fun _ : Fin N => mulAddPowMul N q t + 1)
      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
    (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) zero_le_one (fun l j hj => mem_wtLE_dep_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (ModP.Fbar p) _ (mulAddPowMul N q t + 1) (Fin (N - 1)) a
          (fun b => (FinSubOneFinSub.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem cases_one_eq_gt_one_fin_add {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem prod_inclOf_finSub_fin_eq_gt (hL : FactPrimeFieldFintypeImp) (hS : FactPrimeField19) (hF : FactPrimeFieldCharPMatrix)
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) (γ : ℝ)
    (h6 : (σ i (B (arg47 ρ₀)).det).coeff 0 ≠ 0) (h19 : P ∈ wtEq p _ (ModP.Fbar p) 1 γ)
    (h8 : 0 ≤ γ)
    (hγ : γ ≤ mulKappa9Add N q d t) (h9 : (W : ℝ) = γ * (p : ℝ) ^ mulAddPowMul N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (z : WittPt p (Fin N) S) (x : S),
      ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) z P)
    (h20 : (mulAddPowMul N q t + 1) * mulKappa9Add N q d t + mulMulAddAdd N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = field25 N q d t * mulMulAddAdd N q d t) :
    (∏ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.fn55, i)) ^ mulMulAddAdd N q d t *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P -
      prodMemEraseInclOf p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ cn W a P ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) *
        wtLE p _ (ModP.Fbar p) 1 (mulMulMulAdd N q d t) := by
  classical
  have h10 : mulMulAddAdd N q d t ≤ cn ρ₀ := by omega
  have h11 : (mulAddPowMul N q t + 1) * W ≤ p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) := by
    have h1 : (W : ℝ) ≤ mulKappa9Add N q d t * (p : ℝ) ^ mulAddPowMul N q t := by
      rw [h9]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h14 : W ≤ mulKappa9Add N q d t * p ^ mulAddPowMul N q t := by exact_mod_cast h1
    have h2 : (mulAddPowMul N q t + 1) * mulKappa9Add N q d t ≤ cn ρ₀ - mulMulAddAdd N q d t := by omega
    calc (mulAddPowMul N q t + 1) * W ≤ (mulAddPowMul N q t + 1) * (mulKappa9Add N q d t * p ^ mulAddPowMul N q t) :=
          Nat.mul_le_mul_left _ h14
      _ = p ^ mulAddPowMul N q t * ((mulAddPowMul N q t + 1) * mulKappa9Add N q d t) := by ring
      _ ≤ p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) := Nat.mul_le_mul_left _ h2
  have h22 : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ₀, i)) =
      X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ p ^ mulAddPowMul N q t := inclOf_eq_gt_add_one_eq_zero2 _ _
  have h24 : p ^ mulAddPowMul N q t * cn ρ₀ = (p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W) +
      (mulAddPowMul N q t + 1) * W + p ^ mulAddPowMul N q t * mulMulAddAdd N q d t := by
    rw [Nat.sub_add_cancel h11, ← Nat.mul_add, Nat.sub_add_cancel h10]
  have hsplit : (∏ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.fn55, i)) ^ mulMulAddAdd N q d t *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
        X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ (p ^ mulAddPowMul N q
            t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W)) *
      ((inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ₀, i)) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.fn55, i))) ^ mulMulAddAdd N q d t *
      (X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ ((mulAddPowMul N q t + 1) * W) *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
            (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, h22, ← pow_mul,
        ← pow_mul, h24,
      pow_add, pow_add]
    ring
  have hchain := zeroSucc_f670928_pow_add_one_mul N q d t hF σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ h6 a P W hWs
  have x2 := fbar_fin_eq_gt_add_one_sumMem hS (fbar_fin_eq_gt_add_one_sumMap hL (mapInvDefFactPrime p N q d σ B i (arg47 ρ₀)) h19)
  have h25 : ((mulAddPowMul N q t : ℝ) + 1) * γ ≤ addMulAddAddMulAddAdd N q d t u := by
    have h1 : (((mulAddPowMul N q t + 1) * mulKappa9Add N q d t : ℕ) : ℝ) ≤ addMulAddAddMulAddAdd N q d t u := by
      exact_mod_cast mulAdd_add_one_mul_mulKappa_le_addMul N q d t u
    push_cast at h1
    nlinarith
  have h26 : ∀ j, ∀ l < mulAddPowMul N q t + 1, (casesMotiveEqGtWittVector2 p N q d t i ρ₀ a j).coeff l ∈
      wtLE p _ (ModP.Fbar p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1))) := by
    intro j l hl
    have h := casesMotive_coeff_mem_wtLE_fbar_cases_field N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [cases_one_eq_gt_one_fin_add] at h
  have hE : ∀ j, ∀ l < mulAddPowMul N q t + 1, (casesMotiveEqGtWittVector p N q d t i ρ₀ a j).coeff l ∈
      wtEq p _ (ModP.Fbar p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [casesMotiveEqGtWittVector, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [casesMotiveEqGtWittVector, Fin.cases_succ]
      exact mem_wtEq_dep_iff.2 fun a' ha' =>
        (hL p (ModP.Fbar p) _ (mulAddPowMul N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : FinSubOne N q d), i)) l hl a' ha').2
  have h27 : ev (ModP.Fbar p) (fun _ : Fin (N + 1) => mulAddPowMul N q t + 1)
      (casesMotiveEqGtWittVector2 p N q d t i ρ₀ a + mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a)
        (fbarFinEqGt p N q d t σ B i (arg47 ρ₀) P) - sumMemFieldFbarSupport p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a P ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) *
        wtLE p _ (ModP.Fbar p) 1 (1 * (((mulAddPowMul N q t : ℝ) + 1) * γ)) :=
    add_sub_sum_mem (fbarFinEqGt p N q d t σ B i (arg47 ρ₀) P) x2 h25 zero_le_one
      (casesMotiveEqGtWittVector2 p N q d t i ρ₀ a) (mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a)
      (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) (casesMotiveEqGtWittVector p N q d t i ρ₀ a) h26 hE
          (fun _ => rfl)
  have fn99 : (∏ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.fn55, i)) ^ mulMulAddAdd N q d t *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P -
      prodMemEraseInclOf p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
        X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ (p ^ mulAddPowMul N q
            t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W)) *
      ((((inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ₀, i)) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.fn55, i))) ^ mulMulAddAdd N q d t -
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.n' ρ₀, i)) ^
          mulMulAddAdd N q d t)) *
      (X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ ((mulAddPowMul N q t + 1) * W) *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
            (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
        X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ (p ^ mulAddPowMul N q
            t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W)) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.n' ρ₀, i)) ^
          mulMulAddAdd N q d t) *
      (ev (ModP.Fbar p) (fun _ : Fin (N + 1) => mulAddPowMul N q t + 1)
        (casesMotiveEqGtWittVector2 p N q d t i ρ₀ a + mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a)
          (fbarFinEqGt p N q d t σ B i (arg47 ρ₀) P) - sumMemFieldFbarSupport p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a
              P) := by
    rw [hsplit, prodMemEraseInclOf, ← hchain]
    ring
  rw [fn99]
  have h15 := pow_mul_sub_add_one_mul_div h9 h10 h11
  have h28 : (∏ ρ ∈ Finset.univ.erase ρ₀, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
      (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
      X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ (p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W) ∈
      wtLE p _ (ModP.Fbar p) 1 (((field25 N q d t * mulMulAddAdd N q d t : ℕ) : ℝ) - mulMulAddAdd N q d
              t - ((mulAddPowMul N q t : ℝ) + 1) * γ) := by
    have h1 := prod_mem_pow_mem_wtLE_dep_sum (K := ModP.Fbar p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.f670928 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => inclOf_eq_gt_add_one_mem_wtLE2 (mulAddPowMul N q t) 1 _)
    have h2 := zero_succ_pos_varT_eq_gt_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d)
        (mulAddPowMul N q t) 1 (FinSubOneFinSub.f670928 ρ₀, i)
      (p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W)
    refine mem_wtLE_dep2 (le_of_eq ?_) (mul_mem_wtLE_dep_add h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((field25 N q d t * mulMulAddAdd N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((field25 N q d t * mulMulAddAdd N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W : ℕ) : ℝ) *
        ((1 : FinSubOneFinSub N q d × Fin d → ℝ) (FinSubOneFinSub.f670928 ρ₀, i) / (p : ℝ) ^ mulAddPowMul N q t) =
        (cn ρ₀ : ℝ) - mulMulAddAdd N q d t - ((mulAddPowMul N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, h15]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have h16 := mulMul_mul_field_add N q d t
  have h17 : (mulMulAddAdd N q d t : ℝ) * (field25 N q d t + 1) + mulKappa9Add N q d t + 1 ≤ mulMulMulAdd N q d t := by
    exact_mod_cast h16
  have h29 : (1 : ℝ) ≤ mulMulAddAdd N q d t := by
    have := add_mul_le_mulMul N q d t
    have h4 : 1 ≤ mulMulAddAdd N q d t := by omega
    exact_mod_cast h4
  have h18 : ((field25 N q d t * mulMulAddAdd N q d t : ℕ) : ℝ) = (field25 N q d t : ℝ) * mulMulAddAdd N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ₀, i)) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn55, i)) ∈
        wtLE p _ (ModP.Fbar p) 1 2 := by
      have h := mul_mem_wtLE_dep_add (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p)
          (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) 1 (FinSubOneFinSub.f670928 ρ₀, i))
        (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) 1
            (FinSubOneFinSub.fn55, i))
      refine mem_wtLE_dep2 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.n' ρ₀, i)) ∈
        wtLE p _ (ModP.Fbar p) 1 2 :=
      mem_wtLE_dep2 (by simp only [Pi.one_apply]; norm_num)
          (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d)
              (mulAddPowMul N q t) 1 _)
    have x3 : X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ ((mulAddPowMul N q t + 1) * W) *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P ∈
        wtLE p _ (ModP.Fbar p) 1 (((mulAddPowMul N q t : ℝ) + 1) * γ + γ) := by
      refine mem_wtLE_dep2 (le_of_eq ?_) (mul_mem_wtLE_dep_add
          (zero_succ_pos_varT_eq_gt_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) 1
        (FinSubOneFinSub.f670928 ρ₀, i) ((mulAddPowMul N q t + 1) * W)) (fbar_fin_eq_gt_add_one N q d t hL i a
            (mem_wtLE h19)))
      have hp : (p : ℝ) ^ mulAddPowMul N q t ≠ 0 := pow_ne_zero _
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, h9]
      push_cast
      field_simp
    have hrel : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ₀, i)) *
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn55, i)) -
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.n' ρ₀, i)) ∈
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (inclOf_finSub_fin_eq_gt3 N q d t u σ B arg47 M M₀ n2 j₁ j₂ i ρ₀)
    have h := mul_mem_mul_wtLE_dep_one_add (pow_sub_pow_mul_mem_mul_wtLE (by norm_num) hx hy x3 hrel
        (mulMulAddAdd N q d t)) h28
    refine mem_mul_wtLE_dep5 ?_ h
    nlinarith [h18, h17, hγ, h29]
  · have x4 := pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p)
        (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) 1 (FinSubOneFinSub.n' ρ₀, i)) (mulMulAddAdd N q d t)
    have h := mul_mem_mul_wtLE_dep_one_add h27 (mul_mem_wtLE_dep_add h28 x4)
    refine mem_mul_wtLE_dep5 ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [h18, h17, hγ, h29]
end Sec41

section main

theorem mem_wtLE_fbar_eq_gt_add_mul {m N : ℕ} {P' : Alg (ModP.Fbar p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ wtEq p _ (ModP.Fbar p) 1 D)
    (hfr : ∀ k, P' ∈ wtGE p _ (ModP.Fbar p) (indWt {k}) L) (hD : D ≤ N * L + S0)
    (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ wtLE p _ (ModP.Fbar p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_wtLE_dep_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ wdeg p (indWt {k}) b := fun k => mem_wtGE_dep_iff.1 (hfr k) b hb
  have x2 : ∑ k, wdeg p (indWt {k}) b = D := by
    rw [← mem_wtEq_dep_iff.1 hP' b hb, wdeg_eq_sum_mul_wdeg_indWt 1 b]
    simp
  rw [wdeg_eq_sum_mul_wdeg_indWt]
  have hk : ∀ k, (w + c k) * wdeg p (indWt {k}) b ≤
      w * wdeg p (indWt {k}) b + (c k * L + (wdeg p (indWt {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, x2, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    x2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem leImp10 (hL : FactPrimeFieldFintypeImp) (hS : FactPrimeField19) (hR : FactPrimeFieldDecidableEqFin)
    (hT : FactPrimeFieldAlgFin)
    (hF : FactPrimeFieldCharPMatrix) : LeImpOne6 := by
  intro N q d t u hN hd p _ hpk R _ σ B arg47 M M₀ n2 j₁ j₂ h6 c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, inclOfFbarPow, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, h9, hWs⟩ := hT p (ModP.Fbar p) N (mulAddPowMul N q t) P γ hP
  have h9 := h9 hP0
  have h8 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_wtEq_dep_iff.1 hP b hb]
    exact zero_le36 (fun _ => zero_le_one) b
  have h19 : ∀ f : Fin (field25 N q d t * mulMulAddAdd N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = field25 N q d t * mulMulAddAdd N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have h20 : ∀ f : Fin (field25 N q d t * mulMulAddAdd N q d t) → Fin d, ∃ ρ,
      (mulAddPowMul N q t + 1) * mulKappa9Add N q d t + mulMulAddAdd N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ x2 : Fin d, ((mulAddPowMul N q t + 1) * mulKappa9Add N q d t + mulMulAddAdd N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [h19 f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, field_mul_mulMul_eq] at h1
    exact lt_irrefl _ h1
  choose ρ₀ x3 using h20
  have he1 := one_le_field N q t hd
  have heR : (0 : ℝ) < field25 N q d t := by exact_mod_cast he1
  have h22 : (4 : ℝ) + 4 * d * N ≤ mulMulAddAdd N q d t := by exact_mod_cast add_mul_le_mulMul N q d t
  have h16 := mulMul_mul_field_add N q d t
  have h17 : (mulMulAddAdd N q d t : ℝ) * (field25 N q d t + 1) + mulKappa9Add N q d t + 1 ≤ mulMulMulAdd N q d t := by
    exact_mod_cast h16
  have h24 : γ ≤ mulKappa9Add N q d t := hγ
  have h25 : (mulKappa9Add N q d t : ℝ) = N * (kappa9 N q t + kappa8 N q) * mulMulAddAdd N q d t := by
    unfold mulKappa9Add; push_cast; ring
  refine ⟨∑ f, prodMemEraseInclOf p N q d t σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have x4 := sumMem_mem_wtLE_fbar_add_sub N q d t hL hR σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((mulAddPowMul N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
          (by norm_num)
      (by norm_num) (fun l => by rw [cases_one_eq_gt_one_fin_add]; simp) (by norm_num)
      (by rw [cases_one_eq_gt_one_fin_add]; exact mem_wtLE
            (fbar_fin_eq_gt_add_one_sumMem hS (fbar_fin_eq_gt_add_one_sumMap hL _ hP)))
    have h := prodMem_mem_wtLE_fbar_mul N q d t σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl x4 (h19 f)
    refine mem_wtLE_dep2 ?_ h
    have h10 : mulMulAddAdd N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := x3 f; omega
    have h11 : (mulAddPowMul N q t + 1) * W ≤ p ^ mulAddPowMul N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - mulMulAddAdd N q d t) := by
      have h1 : (W : ℝ) ≤ mulKappa9Add N q d t * (p : ℝ) ^ mulAddPowMul N q t := by
        rw [h9]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h14 : W ≤ mulKappa9Add N q d t * p ^ mulAddPowMul N q t := by exact_mod_cast h1
      have h2 : (mulAddPowMul N q t + 1) * mulKappa9Add N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - mulMulAddAdd N q d t := by
        have := x3 f; omega
      calc (mulAddPowMul N q t + 1) * W ≤ (mulAddPowMul N q t + 1) * (mulKappa9Add N q d t * p ^ mulAddPowMul N q t) :=
            Nat.mul_le_mul_left _ h14
        _ = p ^ mulAddPowMul N q t * ((mulAddPowMul N q t + 1) * mulKappa9Add N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have h15 := pow_mul_sub_add_one_mul_div h9 h10 h11
    have e1 : ((p ^ mulAddPowMul N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - mulMulAddAdd N q d t) - (mulAddPowMul N
        q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ mulAddPowMul N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - mulMulAddAdd
            N q d t -
          ((mulAddPowMul N q t : ℝ) + 1) * γ := by rw [mul_one_div, h15]
    rw [e1]
    push_cast
    nlinarith [h17, h24, h8]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((kappa11 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (field25 N q d t : ℝ)) with h26
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
      rw [hA]; exact_mod_cast h
    have h27 : t0 * field25 N q d t = 1 / 2 := by rw [h26]; field_simp
    have h28 : 0 < t0 := by rw [h26]; positivity
    set r3 : ℝ := ((mulAddPowMul N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((kappa9 N q t : ℝ) * mulMulAddAdd N q d t * ∑ k, c (ρ₀ f) k + N * kappa8 N q * mulMulAddAdd N q d t) with h29
    have hP' := fbar_fin_eq_gt_add_one_sumMap hL (mapInvDefFactPrime p N q d σ B i (arg47 (ρ₀ f))) hP
    have h30 : fbarFinEqGt p N q d t σ B i (arg47 (ρ₀ f)) P ∈ wtLE p _ (ModP.Fbar p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) r3 := by
      refine fbar_fin_eq_gt_add_one_sumMem2 hS _ ?_
      have hw : (fun k : Fin N => (mulAddPowMul N q t :
          ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
              Fin (N + 1) → ℝ) k.succ) =
          fun k => ((mulAddPowMul N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := mem_wtLE_fbar_eq_gt_add_mul (w := ((mulAddPowMul N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (kappa9 N q t : ℝ) * mulMulAddAdd N q d t) (S0 := N * kappa8 N q * mulMulAddAdd N q d t)
        (fun k => by have := hfr (arg47 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [h25] at h24; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine mem_wtLE_dep2 (le_of_eq ?_) h
      rw [h29]
      try ring
    have x4 := sumMem_mem_wtLE_fbar_add_sub N q d t hL hR σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f) a P
      (fun x => absInlEq12 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
          (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) r3 rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith
              [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) h30
    have h := prodMem_mem_wtLE_fbar_mul N q d t σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f) _ W a P
        (fun x => absInlEq12 N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((kappa9 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * kappa8 N q) + t0) _
          (fun _ => rfl) rfl x4 (h19 f)
    refine mem_wtLE_dep2 ?_ h
    rw [absZero_zero_div_eq_mul_kappa11_mul N q t u hd h']
    have h10 : mulMulAddAdd N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := x3 f; omega
    have h11 : (mulAddPowMul N q t + 1) * W ≤ p ^ mulAddPowMul N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - mulMulAddAdd N q d t) := by
      have h1 : (W : ℝ) ≤ mulKappa9Add N q d t * (p : ℝ) ^ mulAddPowMul N q t := by
        rw [h9]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h14 : W ≤ mulKappa9Add N q d t * p ^ mulAddPowMul N q t := by exact_mod_cast h1
      have h2 : (mulAddPowMul N q t + 1) * mulKappa9Add N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - mulMulAddAdd N q d t := by
        have := x3 f; omega
      calc (mulAddPowMul N q t + 1) * W ≤ (mulAddPowMul N q t + 1) * (mulKappa9Add N q d t * p ^ mulAddPowMul N q t) :=
            Nat.mul_le_mul_left _ h14
        _ = p ^ mulAddPowMul N q t * ((mulAddPowMul N q t + 1) * mulKappa9Add N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have h15 := pow_mul_sub_add_one_mul_div h9 h10 h11
    have e1 : ((p ^ mulAddPowMul N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - mulMulAddAdd N q d t) - (mulAddPowMul N
        q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ mulAddPowMul N q t) =
            (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - mulMulAddAdd N q d t -
          ((mulAddPowMul N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← h15]; ring
    rw [e1, h29, ← hA]
    push_cast
    have h18 : (field25 N q d t : ℝ) * mulMulAddAdd N q d t * t0 = mulMulAddAdd N q d t / 2 := by
      rw [mul_comm (field25 N q d t : ℝ), mul_assoc, mul_comm (field25 N q d t : ℝ) t0, h27]; ring
    linarith [h18, h22]
  · have eqGt5 : (∑ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i))) ^ (field25 N q d t * mulMulAddAdd N q d t) =
        ∑ f : Fin (field25 N q d t * mulMulAddAdd N q d t) → Fin d, ∏ ρ,
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have fn99 : inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a P - ∑ f,
        prodMemEraseInclOf p N q d t σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t -
          ((∑ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (X (FinSubOneFinSub.f670928 ρ, i))) ^
            field25 N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (X (FinSubOneFinSub.fn55, i))) ^ mulMulAddAdd N q d t) *
          ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
              (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P +
        ∑ f : Fin (field25 N q d t * mulMulAddAdd N q d t) → Fin d,
          ((∏ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn55, i)) ^
              mulMulAddAdd N q d t *
            ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
                (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P -
          prodMemEraseInclOf p N q d t σ B arg47 M M₀ n2 j₁ j₂ i (ρ₀ f)
              (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← eqGt5, inclOfFbarPow, mul_pow, ← pow_mul]
      ring
    rw [fn99]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
        prod_inclOf_finSub_fin_eq_gt N q d t u hL hS hF σ B arg47 M M₀ n2 j₁ j₂ i
      (ρ₀ f) _ W a P γ (h6 i (arg47 (ρ₀ f))) hP h8 hγ h9 hWs (x3 f) (h19 f))
    have hx : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn235, i)) ∈
        wtLE p _ (ModP.Fbar p) 1 ((field25 N q d t : ℝ) + 1) :=
      mem_wtLE_dep2 (by simp only [Pi.one_apply]; linarith)
          (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d)
              (mulAddPowMul N q t) 1 _)
    have hs : ∑ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i)) ∈
        wtLE p _ (ModP.Fbar p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      mem_wtLE_dep2 (by simp only [Pi.one_apply]; rfl)
          (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d)
              (mulAddPowMul N q t) 1 _)
    have hy : (∑ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.f670928 ρ, i))) ^ field25 N q d t *
          inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn55, i)) ∈
        wtLE p _ (ModP.Fbar p) 1 ((field25 N q d t : ℝ) + 1) :=
      mem_wtLE_dep2 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hs (field25 N q d t)) (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p)
            (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) 1 (FinSubOneFinSub.fn55, i)))
    have h := pow_sub_pow_mul_mem_mul_wtLE (by positivity) hx hy
        (fbar_fin_eq_gt_add_one N q d t hL i a (mem_wtLE hP))
      (inclOf_finSub_fin_eq_gt4 N q d t u σ B arg47 M M₀ n2 j₁ j₂ i) (mulMulAddAdd N q d t)
    refine mem_mul_wtLE_dep5 ?_ h
    nlinarith [h17, h24, h8]
end main

theorem leImp32 : LeImpOne6 :=
  leImp10 factPrime15 factPrime13 factPrime10 factPrime14
      factPrime115


end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
