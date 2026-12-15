import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval
import Arithmetic.CoreLib.JetTheory.OneVariableImp

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq.NSAevalZeroOne
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_wtLE_dep7 {x y : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K ω x) (h : x ≤ y) :
    Q ∈ wtLE p dep K ω y :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

theorem wtLE2 {x y : ℝ} (h : x ≤ y) : wtLE p dep K ω x ≤ wtLE p dep K ω y :=
  fun _ hQ => mem_wtLE_dep7 hQ h

theorem one_alg_mem_wtLE_zero : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K ω 0)) 0

theorem alg_dep_mem_wtLE_dep {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : Alg K dep) ∈ wtLE p dep K ω x := by
  rw [← mul_one (C c : Alg K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_wtLE_dep7 one_alg_mem_wtLE_zero hx)

theorem wtLE_mul_wtLE_le_wtLE (x y : ℝ) : wtLE p dep K ω x * wtLE p dep K ω y ≤ wtLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_wtLE_dep_add ha hb

theorem mem_mul2 {M M' N N' : Submodule K (Alg K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Alg K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_mul_wtLE_dep_add2 (M : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ M * wtLE p dep K ω x) (hQ : Q ∈ wtLE p dep K ω y) :
        P * Q ∈ M * wtLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * wtLE p dep K ω x * wtLE p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul2 le_rfl (wtLE_mul_wtLE_le_wtLE x y) h1

theorem mul_mem_mul_wtLE_dep_add3 (M : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ wtLE p dep K ω x) (hQ : Q ∈ M * wtLE p dep K ω y) :
        P * Q ∈ M * wtLE p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_wtLE_dep_add2 M hQ hP

theorem mul_mem_mul_wtLE_dep_add (A B : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ A * wtLE p dep K ω x) (hQ : Q ∈ B * wtLE p dep K ω y) :
        P * Q ∈ (A * B) * wtLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * wtLE p dep K ω x * (B * wtLE p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul2 le_rfl (wtLE_mul_wtLE_le_wtLE x y) h1

theorem mem_mul_wtLE_dep4 (M : Submodule K (Alg K dep)) {x y : ℝ} {P : Alg K dep}
    (hP : P ∈ M * wtLE p dep K ω x)
    (h : x ≤ y) : P ∈ M * wtLE p dep K ω y :=
  mem_mul2 le_rfl (wtLE2 h) hP

theorem mem_mul_wtLE_dep2 (M : Submodule K (Alg K dep)) {x : ℝ} (hx : 0 ≤ x) {P : Alg K dep}
    (hP : P ∈ M) :
    P ∈ M * wtLE p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (mem_wtLE_dep7 (one_alg_mem_wtLE_zero (p := p) (ω := ω)) hx)

theorem prod_mem_wtLE_dep_sum_mem {α : Type} (S : Finset α) (f : α → Alg K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ wtLE p dep K ω (c i)) : ∏ i ∈ S, f i ∈ wtLE p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_alg_mem_wtLE_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_wtLE_dep_add (h j (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_mem_le_wtLE_dep_card_mul {α : Type} [DecidableEq α] (M : Submodule K (Alg K dep))
    (A : α → Submodule K (Alg K dep))
    (y : α → Alg K dep) {a b c e β : ℝ} (h6 : e + a ≤ β) (h8 : b ≤ β) (h9 : c ≤ β)
    (hA : ∀ i, A i ≤ wtLE p dep K ω e)
    (hy : ∀ i, y i ∈ A i * wtLE p dep K ω a ⊔ M * wtLE p dep K ω b) (hc : ∀ i, y i ∈ wtLE p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ wtLE p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * wtLE p dep K ω (S.card * a) ⊔ M * wtLE p dep K ω
        (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_alg_mem_wtLE_zero
    · have h1 : (1 : Alg K dep) ∈ (1 : Submodule K (Alg K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_alg_mem_wtLE_zero (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨x2, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
        mem_wtLE_dep7 (mul_mem_wtLE_dep_add (hA j hx) (x2 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, field104, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨oneLe2, hy1, y2, hy2, h10⟩ := Submodule.mem_sup.1 (hy j)
    have h11 : x1 ∈ wtLE p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v fn94 => mul_mem_wtLE_dep_add (x2 hu) fn94) hx1
    have e1 : y j * (x1 + field104) = oneLe2 * x1 + y2 * x1 + y j * field104 := by rw [← h10]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
        (Submodule.mem_sup_right ?_)
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add2 M hy2 h11)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h6 hn])
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add3 M (hc j) hx2) (by push_cast; nlinarith)

theorem prod_mem_sub_prod_mem_mul_wtLE {α : Type} [DecidableEq α] (M : Submodule K (Alg K dep)) (x y : α → Alg K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * wtLE p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ wtLE p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ wtLE p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * wtLE p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have h6 : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi))
        (fun i hi => hx i (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add3 M (hx j h6) ih') (by linarith)
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add2 M (hxy j h6)
        (prod_mem_wtLE_dep_sum_mem S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem pow_sub_pow_mem_mul_wtLE_dep (M : Submodule K (Alg K dep)) {x y : Alg K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * wtLE p dep K ω b) (hx : x ∈ wtLE p dep K ω c) (hy : y ∈ wtLE p dep K ω c)
    (n : ℕ) :
    x ^ n - y ^ n ∈ M * wtLE p dep K ω (b + n * c) := by
  have key := prod_mem_sub_prod_mem_mul_wtLE M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => mem_mul_wtLE_dep4 M hxy (by linarith)) (fun _ _ => hx)
        (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section fn90
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_sub_aeval_mem_mul_wtLE_dep (M : Submodule K (Alg K dep)) (x y : Fin 2 → Alg K dep) {b c : ℝ}
    (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * wtLE p dep K ω b) (hx : ∀ j, x j ∈ wtLE p dep K ω c)
    (hy : ∀ j, y j ∈ wtLE p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * wtLE p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := prod_mem_sub_prod_mem_mul_wtLE M (fun j => x j ^ s j) (fun j => y j ^ s j) b
      (fun j => (s j : ℝ) * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => pow_sub_pow_mem_mul_wtLE_dep M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => pow_mem_wtLE_dep (hx j) (s j))
    (fun j _ => pow_mem_wtLE_dep (hy j) (s j))
  refine mem_mul_wtLE_dep4 M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem aeval_eq_gt_mul_eq_pow_mul {S : Type} [CommRing S] [Algebra K S]
    {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v j) h =
        g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def aevalZeroOneSubMul (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem aeval_aevalZero_eq_aeval_zero_one_sub {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K)
    (v : Fin 2 → S) :
    aeval v (aevalZeroOneSubMul j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [aevalZeroOneSubMul, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem aevalZero_ne_zero (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) :
    aevalZeroOneSubMul j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [aeval_aevalZero_eq_aeval_zero_one_sub, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K)
            j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem aevalZero_isHomogeneous (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) :
    (aevalZeroOneSubMul j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [aevalZeroOneSubMul, aeval_def]
  exact this

end fn90

section aux10
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem inclOf_eq_gt_add_one_mem_wtLE3 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    inclOf p (fun _ : κ => n + 1) K (X l) ∈ wtLE p (fun _ : κ => n + 1) K 1 1 := by
  simpa using NSEq30.mem_wtLE_dep5 (inclOf_dep_mem_wtEq (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem inclOf_eq_gt_add_one_pow_mem {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ)
    (e : ℕ) : inclOf p (fun _ : κ => n + 1) K (X l) ^ e ∈ wtLE p (fun _ : κ => n + 1) K 1 e := by
  simpa using pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := K) n l) e

theorem fbar_fin_eq_gt_mulAdd_add_one (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    {P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1} {γ : ℝ} (hP : P ∈ wtEq p _ _ 1 γ) :
    ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P ∈
      wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 γ := by
  have hz : ∀ j, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (mulAddPowMul N q t + 1) Finset.univ) 1 (mulAddPowMul N q t) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a j) := by
    intro j
    refine NSAux32.LeCoeffMemMulPow.aux16 fun b _ => ?_
    have h1 : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (mulAddPowMul N q t + 1) Finset.univ) 0 (mulAddPowMul N q t)
        (WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p)
          fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact NSEq30.algebraMap_alg_dep_mem _
    have h2 := leCoeff_dep_mem_pow (p := p) (K := ModP.Fbar p)
      (dep := fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (n := mulAddPowMul N q t + 1) Finset.univ
      (FinSubOneFinSub.y b j, i) (mulAddPowMul N q t)
    exact (h1.mul h2).aux409 (by simp)
  simpa using NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) hz (NSEq30.mem_wtLE_dep5 hP)

theorem inclOf_mulAdd_add_one (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    {P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1} {γ : ℝ} (hP : P ∈ wtEq p _ _ 1 γ) :
    inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a P ∈
      wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 (mulMulAddAdd N q d t + γ) :=
  mul_mem_wtLE_dep_add (inclOf_eq_gt_add_one_pow_mem (mulAddPowMul N q t) _ _) (fbar_fin_eq_gt_mulAdd_add_one i a hP)

end aux10

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem prod_mem_nullEq_add_one (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {h6 : ℝ} (hDs : 0 ≤ h6)
    (h8 : (d : ℝ) * mulMulMulAdd N q d t ≤ addMulAddAddMulAddAdd N q d t u)
    (h9 : (d : ℝ) * (mulMulAddAdd N q d t + mulMulMulAdd N q d t) ≤ addMulAddAddMulAddAdd N q d t u)
    (x r : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
    (hr1 : ∀ i, r i ∈ wtLE p _ _ 1 (mulMulMulAdd N q d t))
    (h10 : ∀ i, r i ∈ wtLE p _ _ (fun x => absInlEq12 N q d t c h' x.1) (absZeroEq24 N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) * wtLE p _ _ 1 (mulMulMulAdd N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (ModP.Fbar p)
        {inclOf p _ (ModP.Fbar p) (X (FinSubOneFinSub.eq12, i)) ^ mulMulAddAdd N q d t} ⊔
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p _ _ 1 (mulMulMulAdd N q d t))
    (hxg : ∀ i, x i ∈ wtLE p _ _ 1 (mulMulAddAdd N q d t + h6)) :
    ∏ i, x i ∈ (nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 ⊔
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) *
        wtLE p _ _ 1 (d * (mulMulAddAdd N q d t + h6 + mulMulMulAdd N q d t)) := by
  classical
  have h11 : (0 : ℝ) ≤ mulMulAddAdd N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ mulMulMulAdd N q d t := Nat.cast_nonneg _
  have h14 : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (ModP.Fbar p)
      {inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.eq12, i)) ^ mulMulAddAdd N q d t} ≤
        wtLE p _ _ 1 (mulMulAddAdd N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact inclOf_eq_gt_add_one_pow_mem (mulAddPowMul N q t) _ (mulMulAddAdd N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (ModP.Fbar p)
      {inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.eq12, i)) ^ mulMulAddAdd N q d t} *
        wtLE p _ _ 1 (mulMulMulAdd N q d t : ℝ) ⊔ (relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
                (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p _ _ 1
                (mulMulMulAdd N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (prod_mem_le_wtLE_dep_card_mul (relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
      (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) _ r (a := (mulMulMulAdd N q d t : ℝ))
          (b := (mulMulMulAdd N q d t : ℝ)) (c := (mulMulMulAdd N q d t : ℝ)) (e := (mulMulAddAdd N q d t : ℝ))
              (β := (mulMulAddAdd N q d t : ℝ) + (mulMulMulAdd N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have eqGt5 : ∏ i, r i ∈ nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
      (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 := by
    simp only [nullEqFin4, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact mem_wtLE_dep7 (prod_mem_wtLE_dep_sum_mem _ _ (fun _ => (mulMulMulAdd N q d t : ℝ)) fun i _ => hr1 i)
          (by simpa using h8)
    · refine mem_wtLE_dep7 (prod_mem_wtLE_dep_sum_mem _ _ (fun _ => absZeroEq24 N q d t u h' 0 / d) fun i _ => h10 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v fn94 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (wtLE2 h8 fn94))
        (Submodule.mul_le.2 fun u hu v fn94 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (wtLE2 h9 fn94))) key
  have hdiff := prod_mem_sub_prod_mem_mul_wtLE (relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
      (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) x r 0
          (fun _ => (mulMulAddAdd N q d t : ℝ) + h6 + (mulMulMulAdd N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_mul_wtLE_dep4 _ (hxr i) (by linarith))
        (fun i _ => mem_wtLE_dep7 (hxg i) (by linarith))
    (fun i _ => mem_wtLE_dep7 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact mem_mul2 le_sup_right (wtLE2 (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact mem_mul_wtLE_dep2 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Submodule.mem_sup_left eqGt5)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem mvPolynomial_fin_mem_and_of_exists_fin {α1 : Type} (V : Submodule K (Alg K dep)) (adm : α1 → Prop)
    (ψ : Fin d → Alg K dep)
    (x : Fin d → α1 → Alg K dep) (And3 : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → Alg K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → α1, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * wtLE p dep K 1 δ₀)
    (h6 : ∃ c, adm c) (h8 : ∀ i (N1 : Submodule K (Alg K dep)), (∀ c, adm c → x i c ∈ N1) →
      ∃ h ∈ And3 i, form i h ∈ N1 * wtLE p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ And3 i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * wtLE p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ And3 i) ∧
      ∀ ch : Fin d → α1, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * wtLE p dep K 1
            (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → α1) → Fin d → Alg K dep :=
          fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → α1) → Alg K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → α1) (z : Alg K dep) (g : Fin d → Alg K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi x2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), x2]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let N1 : Submodule K (Alg K dep) := ⨅ (ch : Fin d → α1) (_ : ∀ i, adm (ch i)),
        (V * wtLE p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ N1 := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i
            (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨h9, x3, hjm⟩ := h8 j N1 hNN
      refine ⟨Function.update h j h9, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using x3
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j h9) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : N1 * wtLE p dep K 1 b ≤
            (V * wtLE p dep K 1 (δ₀ + (insert j s).card * b)).comap
                (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add2 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := h6
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_mem_wtLE_dep_mul (x : Fin 2 → Alg K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ wtLE p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
        aeval x h ∈ wtLE p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_wtLE_dep7 (prod_mem_wtLE_dep_sum_mem _ _ (fun j => (s j : ℝ) * c)
    fun j _ => pow_mem_wtLE_dep (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem inclOf_eq_gt_add_one_subOne_mem [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (j : Fin N) :
    inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j) ∈ wtLE p (fun _ : ι => m + 1) K 1
            ((N - 1 : ℕ) : ℝ) := by
  have e : inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => inclOf p (fun _ : ι => m + 1) K
          (X (y b (oneLtOne j i)))).det := by
    simp only [subOnePow2, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : Alg K fun _ : ι => m + 1) ∈ wtLE p _ K 1 0 := by
    simpa using pow_mem_wtLE_dep (neg_mem (one_alg_mem_wtLE_zero (p := p) (ω := (1 : ι → ℝ))
        (dep := fun _ : ι => m + 1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) =>
      inclOf p (fun _ : ι => m + 1) K (X (y b (oneLtOne j i)))).det ∈
      wtLE p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := prod_mem_wtLE_dep_sum_mem (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        inclOf p (fun _ : ι => m + 1) K (X (y b (oneLtOne j i)))) (s i) i) (fun _ => 1)
      (fun i _ => inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := K) m _)
    simpa using this
  simpa using mul_mem_wtLE_dep_add h1 h2

end pair

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq.NSAevalZeroOne
