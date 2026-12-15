import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.EvalEqCoeffMem
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.OneTheoremImp

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem elimZero_den_num_monomial {I : Mon fun _ : α ⊕ β => n}
    {v : VarT fun _ : α ⊕ β => n} (fn94 : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (elimZeroEqGt p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero fn94 ?_
  rw [ha]
  simp [elimZeroEqGt, Finsupp.mem_support_iff.1 fn94]

omit [CharP K p] in
private theorem eqGt_inl_eq_zero (N : NSEq.AlgEqGt K n α) {J : Mon fun _ : α ⊕ β => n}
    {v : VarT fun _ : α ⊕ β => n} (fn94 : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (NSEq.eqGt10 p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : NSEq.eqGt10 p K n .inl N ∈ wtLE p _ K ω 0 := by
    rw [eqGt_eq_rename_oneTheorem]
    exact rename_oneTheorem_mem_wtLE p K Sum.inl_injective ω 0
      (mem_wtLE_dep_iff.2 fun a _ => by simp [ω, wdeg, Finsupp.weight_apply])
  have tendstoAtTop : 0 < wdeg p ω J := by
    rw [wdeg, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (zero_lt_varWt u).le)) ⟨v, fn94, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 fn94))
      (by simpa [ω] using zero_lt_varWt v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [mem_wtLE_dep_iff.1 (mem_wtLE_dep_sub J hN) a ha, zero_le36 (p := p) hω a]

theorem sumMem_den_num_eqGt (t : ℕ) (N : NSEq.AlgEqGt K n α) (A :
    NSEq.AlgEqGt K n (α ⊕ β)) :
    sumMemEqTo p K n den num t (NSEq.eqGt10 p K n .inl N * A) =
      NSEq.eqGt10 p K n .inl N * sumMemEqTo p K n den num t A := by
  classical
  rw [sumMem_den_num_eq, sumMem_den_num_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, fn94, a, ha⟩ := hI
    simp [elimZero_den_num_monomial den num fn94 ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, mul_eq_sum_mem2, Finset.sum_eq_single (0, I), zero_eq8, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq x2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, fn94⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have h6 : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at fn94 ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v h6 a)
    · rw [eqGt_inl_eq_zero N fn94 h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem sumMem_den_num_one {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    sumMemEqTo p K n den num t 1 = NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [sumMem_den_num_eq, Finset.sum_eq_single 0]
  · simp only [zero_eq8, Module.End.one_apply, pow4, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, NSEq.eval₂HomMapAlgebraMapEqGt, eval₂HomMapAlgebraMapEqGt2, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [eq_field_dep_coeff, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (mem_eqTo_iff_wdeg.2 (by rw [wdeg_zero_mon_dep]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem aux459 {ι κ : Type} {τ : ι → ℝ} (z : WittPt p κ (NSEq.AlgEqGt K n
    ι)) (a : ℝ)
    (hz : ∀ v : VarT fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ wtLE p _ K τ (a * varWt p v))
    (I : Mon fun _ : κ => n) : ev K _ z (monomial I 1) ∈ wtLE p _ K τ (a * wdeg p 1 I) := by
  classical
  have key (s : Finset (VarT fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      wtLE p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * varWt p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using one_alg_mem_wtLE_zero (p := p) (K := K) (ω := τ) le_rfl
    | insert v s fn94 ih =>
      rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
      exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hz v) _) ih
  have e : a * wdeg p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * varWt p v) := by
    simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem elimZero_den_num_one {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : VarT fun _ : α ⊕ β => n) :
    (elimZeroEqGt p K n den num v.1.1).coeff v.1.2 ∈ wtLE p _ K τ (t₀ * (n * c + 1) * varWt p v) := by
  have fn94 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [elimZeroEqGt]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : NSAux32.LeCoeffMemMulPow (eqWtLEMul p K n τ u) ((c : ℤ) + 1) (n - 1)
      (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num l) := by
    intro j hj
    have hb := eval₂HomMapAlgebraMapEqGtGenPtInl_coeff_mem (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [mem_eqWt_iff_mem_wtLE_mul]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : NSAux32.LeCoeffMemMulPow (eqWtLEMul p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-sumMemRangeSubOne n (eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den)) := by
    intro j hj
    have hb := sub_sumMem_coeff_mem
      (fun j hj => eval₂HomMapAlgebraMapEqGt_eq_coeff_mem (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [mem_eqWt_iff_mem_wtLE_mul]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := NSAux32.LeCoeffMemMulPow.mul hrel hinv v.1.2 (by omega)
  rw [mem_eqWt_iff_mem_wtLE_mul] at hb
  simp only [elimZeroEqGt, Sum.elim_inr]
  convert hb using 2
  simp only [u, varWt]
  push_cast
  ring

theorem sumMem_den_num_mem {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : NSEq.AlgEqGt K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ wtLE p _ K τ γ) :
    sumMemEqTo p K n den num t A ∈ wtLE p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [sumMem_den_num_eq]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := mem_eqTo_iff_wdeg.1 hI
  have hL := pow_le_pow_sub hn hd.le
  have x2 := pow_mem_wtLE_dep (eval₂HomMapAlgebraMapEqGt_eq_coeff_mem den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - pow4 p I))
  have x3 := aux459 (elimZeroEqGt p K n den num) (t₀ * (n * c + 1))
    (elimZero_den_num_one den num hden hnum ht₀ hτ) I
  refine wtLE2 ?_ (mul_mem_wtLE_dep_add (mem_wtLE_dep_sub I hA) (mul_mem_wtLE_dep_add x2 x3))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have x4 := wdeg_one_eq_pow (p := p) I
  have he : ((n * (p ^ (n - 1) * t - pow4 p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - wdeg p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, x4]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * wdeg p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := zero_le36 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end ExplicitBounds2.NSEqGtTeichmuller
