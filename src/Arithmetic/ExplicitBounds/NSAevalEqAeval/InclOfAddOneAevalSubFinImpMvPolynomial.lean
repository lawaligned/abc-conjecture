import Arithmetic.ExplicitBounds.NSAevalEqAeval.WittPtMemSpanFbar
import Arithmetic.CoreLib.JetTheory.OneVariableImp

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)

theorem aevalSub_eq_rename_eq (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    aevalSubDef K d r h i =
      rename (fun y => (y, i))
        (aeval (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a]  :
          Fin 2 → MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K)
          h) := by
  rw [aevalSubDef, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section Sec8

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def powMulPowMulTheorem (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K :=
  ![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * X
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow]

private theorem inclOf_eq3 (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    inclOf p (addOneAbbrev r m) K (X y) = (genPt p (addOneAbbrev r m) K y).coeff 0 ^ p ^ m := by
  rw [inclOf, aeval_X, Nat.add_sub_cancel]

private theorem eq_gt_add_one_inclOf_eq_gt {ι S : Type} [CommRing S] [Algebra K S] (ζ : WittPt p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (inclOf p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (genPt p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [genPt, WittVector.coeff_mk]
  rw [inclOf, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (eq_one_coeff_one (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem constDep_add_one_genPt [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (constDep 2 (m + 1)) (genPtPowMul p K r m) (inclOf p (constDep 2 (m + 1)) K h) =
      inclOf p (addOneAbbrev r m) K (aeval (powMulPowMulTheorem K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, eq_gt_add_one_inclOf_eq_gt]
  fin_cases i <;>
    simp only [genPtPowMul, powMulPowMulTheorem, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, inclOf_eq3,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem inclOf_addOne_sub_fin [Fact p.Prime] (j : Fin 2) :
    inclOf p (addOneAbbrev r m) K ((![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] :
            Fin 2 → MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K) j) ∈
      wtLE p (addOneAbbrev r m) K 1 1 := by
  have hj : ((![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] : Fin 2 →
      MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using inclOf_dep_mem_wtLE (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem inclOf_addOne_powMul_mem [Fact p.Prime] (j : Fin 2) :
    inclOf p (addOneAbbrev r m) K (powMulPowMulTheorem K r j) ∈ wtLE p (addOneAbbrev r m) K 1 ((r : ℝ) + 1) := by
  have hj : (powMulPowMulTheorem K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using inclOf_dep_mem_wtLE (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem inclOf_addOne_aeval_sub2 [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (Fbar p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    inclOf p (addOneAbbrev r m) _
              (aeval (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] : Fin 2 →
                  MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Fbar p)) h) -
            inclOf p (addOneAbbrev r m) _ (aeval (powMulPowMulTheorem (Fbar p) r) h) ∈
      relSpanAddOne p (Fbar p) r m k * wtLE p (addOneAbbrev r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] 0 : MvPolynomial
      (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Fbar p)) - powMulPowMulTheorem (Fbar p) r 0 =
      map (Int.castRingHom _) (Arithmetic2.NSFactPrimeField.rel r 2) := by
    simp [Arithmetic2.NSFactPrimeField.rel, powMulPowMulTheorem]
  have e₁ : (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] 1 : MvPolynomial
      (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Fbar p)) - powMulPowMulTheorem (Fbar p) r 1 =
      map (Int.castRingHom _) (Arithmetic2.NSFactPrimeField.rel r 4) + map (Int.castRingHom _) (Arithmetic2.NSFactPrimeField.rel r 3) :=
          by
    simp [Arithmetic2.NSFactPrimeField.rel, powMulPowMulTheorem]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine aeval_sub_aeval_mem_mul_wtLE_dep _ (by positivity) _ _
    (fun j => mem_wtLE_dep3 (inclOf_addOne_sub_fin j) (le_add_of_nonneg_left r.cast_nonneg))
    inclOf_addOne_powMul_mem (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine mem_mul_wtLE_dep_zero _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact inclOf_addOne_fbar_map p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (inclOf_addOne_fbar_map p r m k 4 hk)
      (inclOf_addOne_fbar_map p r m k 3 hk)

private theorem mem_wtLE_addOne_inlAbbrev [Fact p.Prime] {Q : Alg K (addOneAbbrev r m)}
    (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ wtLE p (addOneAbbrev r m) K (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev}) A)
    (h₂ : Q ∈ wtLE p (addOneAbbrev r m) K (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) A)
    (h₃ : Q ∈ wtLE p (addOneAbbrev r m) K (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev}) B)
    (h₄ : Q ∈ wtLE p (addOneAbbrev r m) K (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}) B)
    (h₅ : Q ∈ wtLE p (addOneAbbrev r m) K (indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow,
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ)) 0) :
    Q ∈ wtLE p (addOneAbbrev r m) K τ (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev * A + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow * A + τ
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * B + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ :=
      fun x => τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev * indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev} x + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow * indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} x +
    τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev} x + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev * indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}
        x + S * indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev,
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, indWt]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, indWt, h₁, h₂, h₃, h₄] using hx
  refine mem_wtLE_dep_iff.2 fun a ha => (wdeg_le_wdeg2 hle a).trans ?_
  have e : wdeg p w a = τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev * wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev}) a + τ
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow * wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) a +
      τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev}) a + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev * wdeg p (indWt
          {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}) a +
      S * wdeg p (indWt ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev,
          Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev}ᶜ)) a := by
    simp only [hw, wdeg_eq_sum_mem_support_mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₁ a ha) (hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev),
    mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₂ a ha) (hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow),
    mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₃ a ha) (hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev),
    mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₄ a ha) (hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev),
    mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₅ a ha) hS]

private theorem leCoeff_addOne_add_one2 [Fact p.Prime] (j : Fin 2) :
    NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) (Fbar p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (genPtPowMul p (Fbar p) r m j) := by
  have hu (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) : NSAux32.LeCoeffMemMulPow (eq59 p (addOneAbbrev r m) (Fbar p) (m + 1) Finset.univ) 1 m
      (genPt p (addOneAbbrev r m) (Fbar p) y) :=
    (leCoeff_dep_mem_pow Finset.univ y m).aux409 (by simp)
  fin_cases j
  · exact (((hu Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev).pow r).mul (hu Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev)).aux409 (by push_cast; ring)
  · exact (((hu Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev).pow r).mul (hu Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow)).aux409 (by push_cast; ring)

private theorem fbar_constDep_add_one [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : mulPowMulMulAddMul r s l m ≤ k) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : Alg (Fbar p) (constDep 2 (m + 1))}
    (hx : x ∈ spanAbsExistsMemExists p (Fbar p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (Fbar p) (constDep 2 (m + 1)) (genPtPowMul p _ r m) x ∈
      Submodule.span (Fbar p) (absMemSpan p r s l m k τ) *
        wtLE p (addOneAbbrev r m) _ 1 (2 * mulAddMulSub r s l m + ((r : ℝ) + 1) * δ) := by
  suffices spanAbsExistsMemExists p (Fbar p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (Fbar p) (absMemSpan p r s l m k τ) *
        wtLE p (addOneAbbrev r m) _ 1 (2 * mulAddMulSub r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (Fbar p) (constDep 2 (m + 1)) (genPtPowMul p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨WittPt, hE, h₁, h₂, h₃, h₄, h₅⟩ := eq_fbar_constDep_add p r s l m P hr hl hp hP
  have h6 : (r + 1) * (2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s)) ≤ mulPowMulMulAddMul r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have h8 : WittPt ∈ absMemSpan p r s l m k τ :=
    ⟨wittPt_mem_span_fbar p r s l m k P WittPt hr hl hp hk hP hE,
      mem_wtLE_dep3 (wittPt_mem_wtLE_addOne p r s l m WittPt hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast h6),
      mem_wtLE_addOne_inlAbbrev τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) : inclOfSectionVariable p (Fbar p) r m y ∈ wtLE p (addOneAbbrev r m) (Fbar p) 1 1 :=
      by
    unfold inclOfSectionVariable
    simpa using inclOf_dep_mem_wtLE (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (Fbar p) y)
  have x2 := NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) (leCoeff_addOne_add_one2 (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span h8)
    (mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (mul_mem_wtLE_dep_add (hX _) (hX _)) _) x2) (le_of_eq ?_))
  push_cast
  ring

end Sec8

theorem inclOf_addOne_aeval_sub (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    inclOf p (addOneAbbrev r m) K (aeval (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X
            Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] : Fin 2 → MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) K)
            h) ∈
      wtLE p (addOneAbbrev r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using aeval_mem_wtLE_dep_mul zero_le_one _ inclOf_addOne_sub_fin h δ hh

theorem inclOf_addOne_aeval_sub_fin_imp_mvPolynomial (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : mulPowMulMulAddMul r s l m ≤ k) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (Fbar p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (h6 : inclOf p _ (Fbar p) h ∈ spanAbsExistsMemExists p (Fbar p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    inclOf p (addOneAbbrev r m) _
            (aeval (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] : Fin 2 →
                MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Fbar p)) h) ∈
      Submodule.span _ (absMemSpan p r s l m k τ) *
          wtLE p (addOneAbbrev r m) _ 1 (2 * mulAddMulSub r s l m + ((r : ℝ) + 1) * δ) ⊔
        relSpanAddOne p _ r m k * wtLE p (addOneAbbrev r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold Arithmetic2.NSFactPrimeField.mulAddOne4; positivity) (by omega))) hk
  have hE := fbar_constDep_add_one hr hl hp hk τ hτ δ h6
  rw [constDep_add_one_genPt] at hE
  have hsum := add_mem (Submodule.mem_sup_right (inclOf_addOne_aeval_sub2 hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end ExplicitBounds2.NSAevalEqAeval
