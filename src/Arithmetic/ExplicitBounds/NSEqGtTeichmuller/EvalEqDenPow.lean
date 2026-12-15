import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.SumMemEqToEq
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroInrCoeffMem

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Sec131

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem wtEq_mul_wtEq_le {ι κ : Type} (r : WittPt p κ (NSEq.AlgEqGt K n ι)) (w w' :
    ℝ) :
    wtEqEqGt p K n w r * wtEqEqGt p K n w' r ≤ wtEqEqGt p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mul_mem_wtEq_dep hX hY, (ev K _ r).map_mul X Y⟩

private theorem one_algEq_mem_wtEq {ι κ : Type} (r : WittPt p κ (NSEq.AlgEqGt K n ι)) :
    (1 : NSEq.AlgEqGt K n ι) ∈ wtEqEqGt p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, mem_wtEq_dep_iff.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, wdeg_zero_mon_dep]

private theorem mul_mem_wtEq_add {ι κ : Type} (r : WittPt p κ (NSEq.AlgEqGt K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : NSEq.AlgEqGt K n ι} (hx : x ∈ wtEqEqGt p K n w r * wtLE p _ K 1
        (a * w))
    (hy : y ∈ wtEqEqGt p K n w' r * wtLE p _ K 1 (a * w')) :
    x * y ∈ wtEqEqGt p K n (w + w') r * wtLE p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (wtEq_mul_wtEq_le r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_wtLE_dep_add hx hy) h

private theorem monomial_one_mem_wtEq {ι κ σ : Type} (r : WittPt p κ
    (NSEq.AlgEqGt K n ι))
    (z : WittPt p σ (NSEq.AlgEqGt K n ι)) (a : ℝ)
    (hz : ∀ v : VarT fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ wtEqEqGt p K n (varWt p v) r * wtLE p _ K 1 (a * varWt p v))
    (I : Mon fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ wtEqEqGt p K n (wdeg p 1 I) r * wtLE p _ K 1 (a * wdeg p 1 I) := by
  classical
  have h1 : (1 : NSEq.AlgEqGt K n ι) ∈ wtEqEqGt p K n 0 r * wtLE p _ K 1 (a * 0) := by
    rw [← mul_one (1 : NSEq.AlgEqGt K n ι), mul_zero]
    exact Submodule.mul_mem_mul (one_algEq_mem_wtEq r) (one_alg_mem_wtLE_zero le_rfl)
  have h6 (v : VarT fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      wtEqEqGt p K n (k * varWt p v) r * wtLE p _ K 1 (a * (k * varWt p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact mul_mem_wtEq_add r a ih (hz v)
  have key (s : Finset (VarT fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      wtEqEqGt p K n (∑ v ∈ s, (I v : ℝ) * varWt p v) r *
        wtLE p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * varWt p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s fn94 ih =>
      rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
      exact mul_mem_wtEq_add r a (h6 v (I v)) ih
  have e : wdeg p 1 I = ∑ v ∈ I.support, (I v : ℝ) * varWt p v := by
    simp [wdeg, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem pow_mul_pow_sub_one_mul_sub {ι κ : Type} {a : ℝ} {Q : NSEq.AlgEqGt K n ι}
    (hn : 0 < n)
    {I : Mon fun _ : κ => n} {x : ℕ} (hI : wdeg p 1 I ≤ x)
    (hQ : Q ∈ wtLE p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - pow4 p I)) ∈ wtLE p _ K 1 (n * a * (x - wdeg p 1 I)) := by
  have hL := pow_le_pow_sub hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine wtLE2 (le_of_eq ?_) (pow_mem_wtLE_dep hQ _)
  push_cast [hL, wdeg_one_eq_pow, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end Sec131

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem eval₂HomMapAlgebraMapEqGt_eq_den_pow {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (h6 : NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0) {b : ℕ} {A : NSEq.AlgEqGt K n
        (α ⊕ β)} (h8 : t ≤ b)
    (hA : A ∈ wtLE p _ K 1 b) (hV : NSEq.field11 p K n den num A) :
    NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ^ (n * (b - t)) * sumMemEqTo p K n den num
        t A ∈
      NSEq.wtGEEqGt p K n t b (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff 0 ∈
      wtLE p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using eval₂HomMapAlgebraMapEqGt_eq_coeff_mem (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : Mon (fun _ : α ⊕ β => n) → NSEq.AlgEqGt K n (α ⊕ β) := fun I => D p K I A *
    ((eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - pow4 p I)) *
      ev K _ (elimZeroEqGt p K n den num) (monomial I 1)) with hf
  have h9 : NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ^ (n * (b - t)) * sumMemEqTo p K
      n den num t A =
      ∑ I ∈ eqToFilterEq p (fun _ : α ⊕ β => n) t, f I := by
    rw [sumMem_den_num_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := pow_le_pow_sub hn (mem_eqTo_iff_wdeg.1 hI).le
    have x2 := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) h8)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - pow4 p I) =
        n * (p ^ (n - 1) * b - pow4 p I) := by
      zify [h8, hL, x2]
      ring
    simp only [hf, NSEq.eval₂HomMapAlgebraMapEqGt, eval₂HomMapAlgebraMapEqGt2]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (eqToFinsetDef p (fun _ : α ⊕ β => n) b)
    (fun I => wdeg p 1 I < t) f
  have h10 : (eqToFinsetDef p (fun _ : α ⊕ β => n) b).filter (fun I => wdeg p 1 I < t) =
      eqToFilterEq p _ t := by
    ext I
    rw [Finset.mem_filter, mem_eqTo_iff_wdeg_one_le, mem_eqTo_iff_wdeg]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast h8), h⟩⟩
  rw [h10, sum_mem_eqTo_eq den num hn h6 hA hV] at hsplit
  rw [h9, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, mem_eqTo_iff_wdeg_one_le, not_lt] at hI
  obtain ⟨x3, x4⟩ := hI
  have hm := monomial_one_mem_wtEq (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num)
      (elimZeroEqGt p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [elimZeroEqGt]
      · simpa [varWt, h, mul_assoc] using
          elimZero_inr_coeff_mem den num hden hnum l v.2) I
  have h11 : wtEqEqGt p K n (wdeg p 1 I) (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) ≤
      NSEq.wtGEEqGt p K n t b (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_wtGE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hQ a ha).symm ▸ x4,
      mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hQ a ha).symm ▸ x3⟩
  have hy := mul_mem_wtLE_dep_add (mem_wtLE_dep_sub I hA) (pow_mul_pow_sub_one_mul_sub hn x3 hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' h11 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := zero_le36 (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * wdeg p 1 I + ((b : ℝ) - wdeg p 1 I + n * c * (b - wdeg p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (elimZeroEqGt p K n den num) (monomial I 1) * (D p K I A *
      (eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - pow4 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => wtLE2 hle (mul_mem_wtLE_dep_add hx hy)) hx

end ExplicitBounds2.NSEqGtTeichmuller
