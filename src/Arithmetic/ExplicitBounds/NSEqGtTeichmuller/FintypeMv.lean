import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroEqGt
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

private theorem eq_pow_smul {R σ : Type} [CommRing R] [CharP R p]
    (k : ℕ) (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) :
    ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, (ite_ne_right_iff.1 hm).1.symm⟩

private theorem pow_sub_one_mul2 (hn : 0 < n) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Nat.sub_add_cancel hn, pow_succ, Nat.add_sub_cancel]
  field_simp

private theorem zero_le_wdeg_one2 (I : Mon fun _ : ι => n) : 0 ≤ wdeg p 1 I :=
  zero_le36 (fun _ => zero_le_one) I

private theorem one_le_pow_sub (hn : 0 < n) {m : Mon fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * wdeg p 1 m := by
  have hw : 1 ≤ pow4 p m := by
    obtain ⟨v, fn94⟩ := Finsupp.ne_iff.1 hm
    calc 1 ≤ p ^ v.1.2 * m v := Nat.one_le_iff_ne_zero.2
          (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) fn94)
      _ ≤ pow4 p m := by
        rw [pow4, Finsupp.weight_apply, mul_comm]
        exact Finset.single_le_sum (f := fun v ↦ m v • p ^ v.1.2) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 fn94)
  rw [wdeg_one_eq_pow, mul_left_comm, pow_sub_one_mul2 hn, mul_one]
  exact_mod_cast hw

private theorem one_le_wdeg_one [CharP K p] (hn : 0 < n) (Z : Alg K fun _ : ι => n)
    {J : Mon fun _ : ι => n} (tendstoAtTop : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) :
    1 ≤ wdeg p 1 J := by
  rw [eq_field_dep_coeff, map_pow] at h
  obtain ⟨m, rfl⟩ := eq_pow_smul (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact tendstoAtTop (smul_zero _)
  have e : wdeg p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * wdeg p 1 m := by
    rw [wdeg, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact one_le_pow_sub hn hm

private theorem eval₂Hom_mem_wtLE_eq {σ : Type} (φ : WittVector p K →+* Alg K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ wtLE p (fun _ : ι => n) K 1 0) (x : σ → Alg K fun _ : ι => n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ l, x l ∈ wtLE p (fun _ : ι => n) K 1 δ)
    (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ wtLE p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [eval₂Hom_monomial]
  have h8 : ∀ t : Finset σ,
      ∏ i ∈ t, x i ^ s i ∈ wtLE p (fun _ : ι => n) K 1 ((∑ i ∈ t, s i : ℕ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hx i) (s i)) ih
  refine wtLE2 ?_ (mul_mem_wtLE_dep_add (hφ (F.coeff s)) (h8 s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

private theorem eval₂HomMapAlgebraMap_genPt_eq_gt_coeff [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ} (hF : F.totalDegree ≤ c) :
    (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈
      wtLE p (fun _ : ι => n) K 1 c := by
  classical
  have hx : ∀ l, WittVector.constantCoeff (genPt p (fun _ : ι => n) K l) ∈
      wtLE p (fun _ : ι => n) K 1 ((p : ℝ) / (p : ℝ) ^ n) := fun l ↦ by
    refine mem_wtLE_dep_iff.2 fun a ha ↦ ?_
    rw [show WittVector.constantCoeff (genPt p (fun _ : ι => n) K l) =
        (genPt p (fun _ : ι => n) K l).coeff 0 from rfl,
      NSEq13.genPt_dep_coeff_eq (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [wdeg, Finsupp.weight_single]
    simp [varWt, NSEq13.theoremVarTDep]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (Alg K fun _ : ι => n)))) a ∈ wtLE p (fun _ : ι => n) K 1 0 :=
    fun a ↦ by
      refine mem_wtLE_dep_iff.2 fun m hm ↦ ?_
      rw [RingHom.comp_apply, show ∀ y : WittVector p (Alg K fun _ : ι => n),
          WittVector.constantCoeff y = y.coeff 0 from fun _ ↦ rfl, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq] at hm
      simp [eq_zero51 hm, wdeg_zero_mon_dep]
  have hF' := eval₂Hom_mem_wtLE_eq _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine wtLE2 ?_ (pow_mem_wtLE_dep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, pow_sub_one_mul2 hn, mul_one]
  exact_mod_cast hF

private theorem mul_mem_mul_wtLE_one {N : Submodule K (Alg K fun _ : ι => n)} {x y : Alg K fun _ : ι => n}
    {γ δ : ℝ} (hx : x ∈ N * wtLE p (fun _ : ι => n) K 1 γ)
    (hy : y ∈ wtLE p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * wtLE p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mul_mem_wtLE_dep_add ha hb) h

omit [Fact p.Prime] in
private theorem mem_span_one_alg_eq_gt_mul {y : Alg K fun _ : ι => n} {γ : ℝ}
    (hy : y ∈ wtLE p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : Alg K fun _ : ι => n)} * wtLE p (fun _ : ι => n) K 1 γ := by
  rwa [← Submodule.one_eq_span, one_mul]

variable [Finite ι] {g : Alg K fun _ : ι => n} {c : ℕ}

private theorem pow_mem_span_pow_mon (hg : g ∈ wtLE p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : Mon fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ wdeg p 1 J) :
    ∀ (N k : ℕ) (I : Mon fun _ : ι => n), k ≤ N → wdeg p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * wtLE p (fun _ : ι => n) K 1 (c * k) := by
  classical
  have := Fintype.ofFinite ι
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact mem_span_one_alg_eq_gt_mul (wtLE2 (sub_le_self _ (zero_le_wdeg_one2 I))
      (mem_wtLE_dep_sub I (one_alg_mem_wtLE_zero le_rfl)))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mul_eq_sum_mem2]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h6 : wdeg p 1 I = wdeg p 1 q.1 + wdeg p 1 q.2 := by rw [← hq, wdeg_add_eq_wdeg_add_wdeg]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, zero_eq8, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
          (ih k I (by omega) hI)
        rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ',
          show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine mem_span_one_alg_eq_gt_mul         (wtLE2 ?_ (mul_mem_wtLE_dep_add hg (mem_wtLE_dep_sub I (pow_mem_wtLE_dep hg N))))
        have := zero_le_wdeg_one2        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      have h1 := hD q.1 h0 hz
      have h2 := zero_le_wdeg_one2 (p := p) q.2
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
        refine Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ?_)
        linarith
      have h4 := ih k q.2 (by omega) (by push_cast at hI; linarith)
      rw [show N - k = N + 1 - (k + 1) by omega] at h4
      rw [mul_comm (D p K q.1 g)]
      refine mul_le_mul' le_rfl (wtLE2 ?_) (mul_mem_mul_wtLE_one h4 (mem_wtLE_dep_sub q.1 hg))
      push_cast
      linarith

private theorem pow_add_mul_mem (hg : g ∈ wtLE p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : Mon fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ wdeg p 1 J) (a e : ℕ) (b : ℝ)
    {A : Alg K fun _ : ι => n} (hA : A ∈ wtLE p (fun _ : ι => n) K 1 b) (I : Mon fun _ : ι => n)
    (hI : wdeg p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈
      Submodule.span K {g ^ a} * wtLE p (fun _ : ι => n) K 1 (b + c * e) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 :=
    Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ((zero_le_wdeg_one2 I).trans_lt hI))
  rw [mul_eq_sum_mem2]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h6 : wdeg p 1 I = wdeg p 1 q.1 + wdeg p 1 q.2 := by rw [← hq, wdeg_add_eq_wdeg_add_wdeg]
  have h0 := zero_le_wdeg_one2 (p := p) q.2
  have h1 := pow_mem_span_pow_mon hg hD (a + (k + 1)) k q.1 (by omega) (by push_cast at hI; linarith)
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ, ← Set.singleton_mul_singleton,
    ← Submodule.span_mul_span, mul_assoc] at h1
  have h2 := mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy ↦ mul_mem_wtLE_dep_add
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hg) hx) hy) h1
  refine mul_le_mul' le_rfl (wtLE2 ?_) (mul_mem_mul_wtLE_one h2 (mem_wtLE_dep_sub q.2 hA))
  push_cast
  linarith

private theorem pow_mul_mem_span (hg : g ∈ wtLE p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : Mon fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ wdeg p 1 J)
    (A : Alg K fun _ : ι => n) :
    ∀ (e : ℕ) (I : Mon fun _ : ι => n), wdeg p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', wdeg p 1 I' ≤ wdeg p 1 I ∧
        x = D p K I' (g * A)} * wtLE p (fun _ : ι => n) K 1 (c * e) := by
  classical
  have := Fintype.ofFinite ι
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact zero_le_wdeg_one2 I))
  | succ e ih =>
    intro I hI
    have key := mul_eq_sum_mem2 (p := p) I g A
    have hmem : ((0 : Mon fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [zero_eq8, Module.End.one_apply] at key
    rw [pow_succ, mul_assoc, eq_sub_of_add_eq key.symm, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq ↦ ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span ⟨I, le_rfl, rfl⟩)
        (wtLE2 ?_ (pow_mem_wtLE_dep hg e))
      push_cast
      nlinarith
    obtain ⟨x2, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h6 : wdeg p 1 I = wdeg p 1 q.1 + wdeg p 1 q.2 := by rw [← hq, wdeg_add_eq_wdeg_add_wdeg]
    have h0 : q.1 ≠ 0 := fun h ↦ x2 (Prod.ext h (by rw [← hq, h, zero_add]))
    by_cases hz : D p K q.1 g = 0
    · rw [hz, zero_mul, mul_zero]
      exact Submodule.zero_mem _
    have h1 := hD q.1 h0 hz
    have h4 := ih q.2 (by push_cast at hI; linarith)
    have h5 : Submodule.span K {x | ∃ I', wdeg p 1 I' ≤ wdeg p 1 q.2 ∧ x = D p K I' (g * A)} ≤
        Submodule.span K {x | ∃ I', wdeg p 1 I' ≤ wdeg p 1 I ∧ x = D p K I' (g * A)} :=
      Submodule.span_mono fun x ⟨I', hI', hx⟩ ↦ ⟨I', by linarith, hx⟩
    rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = g ^ e * D p K q.2 A * D p K q.1 g by ring]
    refine mul_le_mul' le_rfl (wtLE2 ?_)
      (mul_mem_mul_wtLE_one (mul_le_mul' h5 le_rfl h4) (mem_wtLE_dep_sub q.1 hg))
    push_cast
    linarith

theorem fintypeMv4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    NSEq.FintypeMvPolynomialWittVector p K n := by
  intro ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ wtLE p (fun _ : ι => n) K 1 c := eval₂HomMapAlgebraMap_genPt_eq_gt_coeff hn F hF
  have hD : ∀ J : Mon fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ wdeg p 1 J :=
    fun J tendstoAtTop h ↦ one_le_wdeg_one hn _ tendstoAtTop h
  refine ⟨?_, fun a b hA ↦ pow_add_mul_mem hg hD a e b hA I hI⟩
  exact_mod_cast pow_mul_mem_span hg hD A e I hI

end ExplicitBounds2.NSEqGtTeichmuller
