import Arithmetic.ExplicitBounds.RothTheorem.FactPrime7
import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def absInlEq17 : Fin n ⊕ Fin (n - 1) → VarT (defMapAlgebraFact n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def oneZeroTheorem (hn : 1 ≤ n) : VarT (defMapAlgebraFact n) := ⟨(1, 0), hn⟩

theorem injective_absInl_eq : Function.Injective (absInlEq17 (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.2) h))
  · exact absurd (congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.1) h) (by simp [absInlEq17])
  · exact absurd (congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.1) h) (by simp [absInlEq17])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem absInl_ne_oneZero (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : absInlEq17 s ≠ oneZeroTheorem hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : VarT (defMapAlgebraFact n) => v.1.2) h
    omega

theorem absInl_eq (hn : 1 ≤ n) (v : VarT (defMapAlgebraFact n)) (fn94 : v ≠ oneZeroTheorem hn) : ∃ s,
    absInlEq17 s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl fn94
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_eq_add_sum (hn : 1 ≤ n) (f : VarT (defMapAlgebraFact n) → ℝ) :
    ∑ v, f v = f (oneZeroTheorem hn) + ∑ s, f (absInlEq17 s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (oneZeroTheorem hn))]
  congr 1
  have h : Finset.univ.erase (oneZeroTheorem hn) = Finset.univ.image absInlEq17 := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨absInl_eq hn v, by rintro ⟨s, rfl⟩; exact absInl_ne_oneZero hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => injective_absInl_eq hab]

theorem weight_eq_sum_mul {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem wdeg_eq_oneZero_mul (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : Mon (defMapAlgebraFact n)) :
    wdeg p ω a = a (oneZeroTheorem hn) * (ω 1 * varWt p (oneZeroTheorem hn)) +
      ∑ s, (a (absInlEq17 s) : ℝ) * (ω (absInlEq17 s).1.1 * varWt p (absInlEq17 s)) := by
  unfold wdeg
  rw [weight_eq_sum_mul, sum_eq_add_sum hn]
  rfl

theorem eqZero_one_eq_zero : eqZeroOneZeroDef 1 = 0 := by simp [eqZeroOneZeroDef]

omit [Fact p.Prime] in
theorem varWt_oneZero_eq_div (hn : 1 ≤ n) : varWt p (oneZeroTheorem hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def oneAddMulEqZeroAbsInl (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * eqZeroOneZeroDef (absInlEq17 s).1.1) * varWt p (absInlEq17 s)

theorem zero_lt_oneAdd {lam : ℝ} (isHomogeneousSubOne2 : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < oneAddMulEqZeroAbsInl p n lam s := by
  have hx : 0 ≤ eqZeroOneZeroDef (absInlEq17 s).1.1 := by unfold eqZeroOneZeroDef; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (zero_lt_varWt (p := p) _)

def symmEqGtTheoremMon (a : Mon (defMapAlgebraFact n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (absInlEq17 s)

theorem symmEq_eq_absInl (a : Mon (defMapAlgebraFact n)) (s : Fin n ⊕ Fin (n - 1)) :
    symmEqGtTheoremMon a s = a (absInlEq17 s) := rfl

omit [Fact p.Prime] in
theorem weight_oneAdd_symmEq_eq (hn : 1 ≤ n) (lam : ℝ) (a : Mon (defMapAlgebraFact n)) :
    Finsupp.weight (oneAddMulEqZeroAbsInl p n lam) (symmEqGtTheoremMon a) =
      wdeg p 1 a - a (oneZeroTheorem hn) * varWt p (oneZeroTheorem hn) + lam * wdeg p eqZeroOneZeroDef a := by
  rw [weight_eq_sum_mul, wdeg_eq_oneZero_mul hn 1 a, wdeg_eq_oneZero_mul hn eqZeroOneZeroDef a]
  simp only
      [symmEq_eq_absInl, oneAddMulEqZeroAbsInl, Pi.one_apply, one_mul, eqZero_one_eq_zero, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (absInlEq17 s) : ℝ) *
      ((1 + lam * eqZeroOneZeroDef (absInlEq17 s).1.1) * varWt p (absInlEq17 s)) =
      a (absInlEq17 s) * varWt p (absInlEq17 s) +
        lam * (a (absInlEq17 s) * (eqZeroOneZeroDef (absInlEq17 s).1.1 * varWt p (absInlEq17 s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_oneAdd_eq_one (lam : ℝ) :
    ∏ s, oneAddMulEqZeroAbsInl p n lam s = (1 + lam) ^ n * ∏ s, varWt p (absInlEq17 (n := n) s) := by
  simp only [oneAddMulEqZeroAbsInl, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [absInlEq17, eqZeroOneZeroDef]

theorem card_fin_sub_one (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_mem_range_pow_add_one_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_oneAdd_le_mul (hn : 1 ≤ n) {lam : ℝ} (isHomogeneousSubOne2 : 0 ≤ lam) :
    ∑ s, oneAddMulEqZeroAbsInl p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_mem_range_pow_add_one_le hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [sum_mem_range_pow_add_one_le hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, oneAddMulEqZeroAbsInl p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [oneAddMulEqZeroAbsInl, absInlEq17, eqZeroOneZeroDef, varWt]
  have eB : ∑ j : Fin (n - 1), oneAddMulEqZeroAbsInl p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [oneAddMulEqZeroAbsInl, absInlEq17, eqZeroOneZeroDef, varWt]
  rw [eA, eB]
  nlinarith


theorem eq318 (hn : 1 ≤ n) {a b : Mon (defMapAlgebraFact n)} {γ : ℝ} (ha : wdeg p 1 a = γ)
    (hb : wdeg p 1 b = γ) (h : symmEqGtTheoremMon a = symmEqGtTheoremMon b) : a = b := by
  have hs : ∀ s, a (absInlEq17 s) = b (absInlEq17 s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases fn94 : v = oneZeroTheorem hn
  · subst fn94
    have e1 := wdeg_eq_oneZero_mul (p := p) hn 1 a
    have e2 := wdeg_eq_oneZero_mul (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := zero_lt_varWt (p := p) (oneZeroTheorem hn)
    have h' : (a (oneZeroTheorem hn) : ℝ) * varWt p (oneZeroTheorem hn) = b (oneZeroTheorem hn) * varWt p (oneZeroTheorem hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := absInl_eq hn v fn94
    exact hs s

theorem absWdeg_ncard_le_add (hn : 1 ≤ n) {lam : ℝ} (isHomogeneousSubOne2 : 0 ≤ lam) (e ν : ℕ) :
    ((absWdegOne p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, varWt p (absInlEq17 (n := n) s))) := by
  have hw := zero_lt_oneAdd (p := p) (n := n) isHomogeneousSubOne2
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg isHomogeneousSubOne2 (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (absWdegOne p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (oneAddMulEqZeroAbsInl p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn symmEqGtTheoremMon ?_ ?_ (imp_abs_weight_le_finite hw _)
    · rintro a ⟨h8, h9⟩
      change Finsupp.weight (oneAddMulEqZeroAbsInl p n lam) (symmEqGtTheoremMon a) ≤ (e : ℝ) + lam * ν
      rw [weight_oneAdd_symmEq_eq hn, h8]
      have h0 : 0 ≤ (a (oneZeroTheorem hn) : ℝ) * varWt p (oneZeroTheorem hn) :=
        mul_nonneg (Nat.cast_nonneg _) (zero_lt_varWt (p := p) _).le
      have h2 : lam * wdeg p eqZeroOneZeroDef a ≤ lam * ν := mul_le_mul_of_nonneg_left h9.le isHomogeneousSubOne2
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact eq318 hn ha hb hab
  have h2 := mul_le6 hw hT
  rw [card_fin_sub_one hn, prod_oneAdd_eq_one] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, oneAddMulEqZeroAbsInl p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have h6 : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, varWt p (absInlEq17 (n := n) s) := Finset.prod_pos fun s _ => zero_lt_varWt (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_oneAdd_le_mul (p := p) hn isHomogeneousSubOne2]) _

def singleMulPow (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : Mon (defMapAlgebraFact n) :=
  Finsupp.single (oneZeroTheorem hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (absInlEq17 s).1.2)
      + Finsupp.mapDomain absInlEq17 b

omit [Fact p.Prime] in
theorem singleMul_absInl_eq (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : singleMulPow p hn e b (absInlEq17 s) = b s := by
  rw [singleMulPow, Finsupp.add_apply, Finsupp.single_eq_of_ne (absInl_ne_oneZero hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective injective_absInl_eq b s

omit [Fact p.Prime] in
theorem singleMul_oneZero_eq_mul (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    singleMulPow p hn e b (oneZeroTheorem hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (absInlEq17 s).1.2 := by
  rw [singleMulPow, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact absInl_ne_oneZero hn s hs),
        add_zero]

theorem wdeg_one_singleMul_eq (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => varWt p (absInlEq17 s)) b < e) : wdeg p 1
        (singleMulPow p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * varWt p (absInlEq17 s) =
      p * ((∑ s, b s * p ^ (absInlEq17 s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((absInlEq17 s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [weight_eq_sum_mul, key] at hb
  have hM : ∑ s, b s * p ^ (absInlEq17 s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (absInlEq17 s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [wdeg_eq_oneZero_mul hn 1, singleMul_oneZero_eq_mul]
  simp only [singleMul_absInl_eq, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, varWt_oneZero_eq_div, hpn]
  push_cast
  field_simp
  ring

theorem pow_mul_sub_one (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, varWt p (absInlEq17 (n := n) s)) ≤
      (absWdegOneEqDef p n e).ncard := by
  have hw : ∀ s, 0 < varWt p (absInlEq17 (n := n) s) := fun s => zero_lt_varWt (p := p) _
  have h1 := pow_card_div_card hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_fin_sub_one hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (singleMulPow p hn e) (fun b hb => wdeg_one_singleMul_eq hn e b hb) ?_
    ((mon_dep_abs_wdeg (p := p) (dep := defMapAlgebraFact n) (e : ℝ)).subset fun a (ha : wdeg p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← singleMul_absInl_eq (p := p) hn e b s, h, singleMul_absInl_eq]

theorem mul_absWdeg_ncard_lt (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (isHomogeneousSubOne2 : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (absWdegOne p n e ν).ncard < (absWdegOneEqDef p n e).ncard := by
  have h8 := absWdeg_ncard_le_add (p := p) hn isHomogeneousSubOne2 e ν
  have x2 := pow_mul_sub_one (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h h8
  have h9 : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg isHomogeneousSubOne2 (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := h9.trans_le heE
  have h6 : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos h6 n).le (pow_nonneg h9.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, varWt p (absInlEq17 (n := n) s) := Finset.prod_pos fun s _ => zero_lt_varWt (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, varWt p (absInlEq17 (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, varWt p (absInlEq17 (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (absWdegOne p n e ν).ncard : ℕ) : ℝ) < (absWdegOneEqDef p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg d)).trans_lt (hmid.trans_le x2)
  exact_mod_cast hfin

end Count

theorem lamOne : LamOneLe := by
  intro n d e ν lam hn he isHomogeneousSubOne2 h
  exact factPrime107 n d e ν fun p _ => mul_absWdeg_ncard_lt (p := p) hn he isHomogeneousSubOne2 h

end ExplicitBounds2.RothTheorem2

end
