module
public import Support.NSAux.NSActOnMem.ActOnMemSupportedAbs
public import Support.NSAux.Count.TotalOfLeTotalOf
public import Support.NSAux.Siegel.Lemmas

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

namespace NSAbsInlEq4

def eq45 (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def eqEq {n m : ℕ} (a : Mon n m) : V n →₀ ℕ :=
  Finsupp.embDomain (eq45 n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem injective_eqEq : Function.Injective (eqEq (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem eqEq_eq (a : Mon n m) (v : Fin n × Fin (m + 1)) : eqEq a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (eq45 n m) _ v).trans (by simp)

theorem weight_eqEq_eq (w : V n → ℕ) (a : Mon n m) : Finsupp.weight w (eqEq a) = a.wt w := by
  rw [Finsupp.weight_apply, eqEq, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [Mon.wt, smul_eq_mul]
  rfl

theorem eq_eqEq {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : Mon n m, eqEq a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact eqEq_eq (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [eqEq, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, fn94⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd fn94
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem eqEq_eq4 {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : Mon n m, eqEq a = d :=
  eq_eqEq fun v fn94 => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, fn94⟩))

theorem field_eq_zero2 (a : Mon n m) (i : Fin n) : a.wt (field7 i) = a (i, 0) := by
  rw [Mon.wt, Fintype.sum_eq_single (i, 0)]
  · simp [field7]
  · intro v fn94
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply fn94; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [field7, this]

theorem pow_eq_sum_oneEq (p : ℕ) (a : Mon n m) : a.wt (pow5 p) = ∑ i, a.wt (oneEqPow p i) := by
  simp only [Mon.wt, pow5, oneEqPow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem pred_monomial_eqEq_one {k : Type*} [CommRing k] (w : V n → ℕ) (a : Mon n m) :
    Pred19 w (a.wt w) (monomial (eqEq a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_eqEq_eq]

section Poly
variable {k : Type*} [CommRing k]

def sumMemSupportMonomialEqEq (u : Mon n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (eqEq a) (u a)

theorem coeff_sumMem_eqEq_eq (u : Mon n m →₀ k) (a : Mon n m) : AddMonoidAlgebra.coeff (sumMemSupportMonomialEqEq u) (eqEq a) = u a := by
  classical
  rw [sumMemSupportMonomialEqEq, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (injective_eqEq h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem sumMem_ne_zero5 {u : Mon n m →₀ k} (hu : u ≠ 0) : sumMemSupportMonomialEqEq u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_sumMem_eqEq_eq u a, h]
  simp

theorem sumMem_mem_supported_abs (u : Mon n m →₀ k) : sumMemSupportMonomialEqEq u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v fn94
  obtain ⟨d, hd, fn94⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 fn94)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), eqEq, Finsupp.support_embDomain,
    Finset.mem_map] at fn94
  obtain ⟨w, _, rfl⟩ := fn94
  exact Nat.le_of_lt_succ w.2.2

theorem coeff_sumMem_eq_sum (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : Mon n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (sumMemSupportMonomialEqEq u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (eqEq a) 1)) d := by
  rw [sumMemSupportMonomialEqEq, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (eqEq a) (u a) = u a • monomial (eqEq a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section finMonFinImpDef
variable (p n m l c T : ℕ)

abbrev finMonDivOneEqLt := Σ i : Fin n, {a : Mon n m // a.wt (oneEqPow p i) < l * T}
abbrev finMonDiv := Σ i : Fin n, {a : Mon n m // (l + c) * T < a.wt (oneEqPow p i)}
abbrev finImpFin := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : Mon n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (oneEqAnd p i0)}
abbrev finMonFinImpDef := finMonDivOneEqLt p n m l T ⊕ finMonDiv p n m l c T ⊕ finImpFin p n m l c T

def fn162 : finMonFinImpDef p n m l c T → ℕ
  | .inl x => x.2.1.wt (addOneMulPowDef p)
  | .inr (.inl x) => x.2.1.wt (addOneMulPowDef p)
  | .inr (.inr x) => x.2.2.1.wt (eqZeroOne p)

def absInlEqGtCoeff [Fact p.Prime] {k : Type*} [CommRing k] (M1 : Matrix (Fin n) (Fin n) (WittVector p k)) :
    finMonFinImpDef p n m l c T → Mon n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (actOn M1 (genPt p k)) (monomial (eqEq a') 1)) (eqEq x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (actOn M1 (genPt p k)) (monomial (eqEq a') 1)) (eqEq x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (actOn M1 (fn282 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (eqEq a') 1)) (eqEq x.2.2.1)

theorem sum_mon_div_pow (x : ℝ≥0∞) (w : V n → ℕ) (P : Mon n m → Prop) :
    ∑' a : {a : Mon n m // P a}, x ^ a.1.wt w = totalOf x w P := by
  rw [totalOf]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem sum_option_fin_finMon (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × finMonFinImpDef p n m l c T, x ^ fn162 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, totalOf (m := m) x (addOneMulPowDef p) (fun a => a.wt (oneEqPow p i) < l * T)
        + ∑ i : Fin n, totalOf (m := m) x (addOneMulPowDef p) (fun a => (l + c) * T < a.wt (oneEqPow p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, totalOf (m := m) x (eqZeroOne p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (oneEqAnd p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sum_mon_div_pow n m x (addOneMulPowDef p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sum_mon_div_pow n m x (addOneMulPowDef p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => sum_mon_div_pow n m x (eqZeroOne p) _

end finMonFinImpDef

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem le_addOne2 (M1 : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : finMonFinImpDef p n m l c T)
    (a' : Mon n m) (h : absInlEqGtCoeff p n m l c T M1 cc a' ≠ 0) : fn162 p n m l c T cc ≤ a'.wt (addOneMulPowDef p) := by
  rcases cc with x | x | x
  · have := pred_addOne_actOn_genPt M1 (pred_monomial_eqEq_one (k := k) (addOneMulPowDef p) a') _ (mem_support_iff.2 h)
    rwa [weight_eqEq_eq] at this
  · have := pred_addOne_actOn_genPt M1 (pred_monomial_eqEq_one (k := k) (addOneMulPowDef p) a') _ (mem_support_iff.2 h)
    rwa [weight_eqEq_eq] at this
  · have := pred_eqZero_actOn_imp M1 x.1 x.2.1 (pred_monomial_eqEq_one (k := k) (addOneMulPowDef p) a') _ (mem_support_iff.2 h)
    rwa [weight_eqEq_eq] at this

variable {M1 : Matrix (Fin n) (Fin n) (WittVector p k)} {u : Mon n m →₀ k}

theorem pred_oneEq_add_mul (hu : ∀ cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T M1 cc a) = 0) (i : Fin n) :
    Pred19 (oneEqPow p i) ((l + c) * T) (ev k (actOn M1 (genPt p k)) (sumMemSupportMonomialEqEq u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := eqEq_eq4 (actOn_mem_supported_abs (genPt_coeff_mem_supported m) M1 (sumMem_mem_supported_abs u)) hd
  rw [weight_eqEq_eq]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_sumMem_eq_sum]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem aux469 (hu : ∀ cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T M1 cc a) = 0) (i : Fin n) :
    MemSupportLe (oneEqPow p i) (l * T) (ev k (actOn M1 (genPt p k)) (sumMemSupportMonomialEqEq u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := eqEq_eq4 (actOn_mem_supported_abs (genPt_coeff_mem_supported m) M1 (sumMem_mem_supported_abs u)) hd
  rw [weight_eqEq_eq]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_sumMem_eq_sum]
  exact hu (.inl ⟨i, a, h⟩)

theorem pred_oneEq_add_mul_add_mul_sum (hu : ∀ cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T M1 cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    Pred19 (oneEqAnd p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (actOn M1 (fn282 p e i0 (X : V n → MvPolynomial (V n) k))) (sumMemSupportMonomialEqEq u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    eqEq_eq4 (actOn_mem_supported_abs (imp_mvPolynomial_coeff_mem m e i0) M1 (sumMem_mem_supported_abs u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := memSupport_field_actOn_imp M1 e i0 i (aux469 hu i) _ hd
    rwa [weight_eqEq_eq, field_eq_zero2] at this
  rw [weight_eqEq_eq]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_sumMem_eq_sum]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end NSAbsInlEq4

open NSAbsInlEq4 in
theorem aux171 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, Struct26 B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := count2 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := ne_zero_and_sum_eq_zero (A := Mon n m) (C := Option (Fin q) × finMonFinImpDef p n m l c T)
    (k := k) (fun a => a.wt (addOneMulPowDef p)) (fun cc => fn162 p n m l c T cc.2) hx0 hx1
    (by rw [sum_option_fin_finMon]; simpa [totalOf] using hx)
    (fun cc a' => absInlEqGtCoeff p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => le_addOne2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨sumMemSupportMonomialEqEq u, sumMem_ne_zero5 hu0, sumMem_mem_supported_abs u, ?_, fun b i => pred_oneEq_add_mul (hsome b) i,
    fun b e i0 i => memSupport_field_actOn_imp (B' b) e i0 i (aux469 (hsome b) i),
    fun b e i0 => pred_oneEq_add_mul_add_mul_sum (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := eqEq_eq4 (sumMem_mem_supported_abs u) hd
  have h6 : ∀ i, a.wt (oneEqPow p i) ≤ (l + c) * T := fun i => by
    have := pred_oneEq_add_mul hnone i (eqEq a) (by rwa [actOn_one_matrix_eq2, genPt_eq])
    rwa [weight_eqEq_eq] at this
  rw [weight_eqEq_eq, pow_eq_sum_oneEq]
  calc ∑ i, a.wt (oneEqPow p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => h6 i
    _ = n * ((l + c) * T) := by simp

end NSAux32
