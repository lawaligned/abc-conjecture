import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinDef

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

section Degree

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : NSEq.SpaceImpSubmodule K R s H)

theorem pow_mem_space_mul {x : R} {a : ℕ} (hx : x ∈ Φ.space a) (n : ℕ) : x ^ n ∈ Φ.space (a * n) := by
  induction n with
  | zero => simpa using Φ.one_mem
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul_mem ih hx

theorem prod_mem_space_sum {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ)
    (h : ∀ i ∈ t, y i ∈ Φ.space (e i)) : ∏ i ∈ t, y i ∈ Φ.space (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one_mem
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul_mem (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algebraMap_mem_space_zero (a : K) : algebraMap K R a ∈ Φ.space 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one_mem

theorem eval₂AlgebraMapComp_mem_space_totalDegree (p : ℕ) [Fact p.Prime] [CharP K p] {σ : Type} {x : σ → R}
    (hx : ∀ i, x i ∈ Φ.space 1) (Q : MvPolynomial σ (WittVector p K)) :
    NSEq.eval₂AlgebraMapComp p K x Q ∈ Φ.space Q.totalDegree := by
  classical
  rw [NSEq.eval₂AlgebraMapComp, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => Φ.mono (le_totalDegree hd) ?_
  simpa [Finsupp.sum] using Φ.mul_mem (algebraMap_mem_space_zero Φ _)
    (prod_mem_space_sum Φ d.support _ _ fun i _ => pow_mem_space_mul Φ (hx i) (d i))

private theorem pderiv_totalDegree_le_totalDegree {σ S : Type} [CommRing S] (i : σ) (P : MvPolynomial σ S) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

end Degree

section Edge

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H g : ℕ} {Φ : NSEq.SpaceImpSubmodule K R s H} {y : R} {ξ : Fin s → R}

private theorem eval₂AlgebraMapComp_option_fin_eq (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (o : Option (Fin s)) :
    NSEq.eval₂AlgebraMapComp p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.space (g - 1) := by
  refine Φ.mono ?_ (eval₂AlgebraMapComp_mem_space_totalDegree Φ p (fun o => ?_) _)
  · have := pderiv_totalDegree_le_totalDegree o E.P
    have := E.totalDegreeLt
    omega
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i

theorem subMul_mem_space (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (hg : 0 < g) :
    E.subMulEval₂AlgebraMapCompOptionFin ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.1 (eval₂AlgebraMapComp_option_fin_eq E (some E.i₀))))
  omega

theorem subMul_mem_space2 (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (hg : 0 < g) :
    E.subMulEval₂AlgebraMapComp ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.2 (eval₂AlgebraMapComp_option_fin_eq E none)))
  omega

omit [CharP K p] in
theorem subMul_mul_subMul_eq (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) :
    E.subMulEval₂AlgebraMapCompOptionFin * E.subMulEval₂AlgebraMapComp = 1 := by
  simp only [NSEq.FinMvPolynomialOption.subMulEval₂AlgebraMapCompOptionFin, NSEq.FinMvPolynomialOption.subMulEval₂AlgebraMapComp]
  linear_combination
    (E.u' * NSEq.eval₂AlgebraMapComp p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.mulEval₂AlgebraMapCompOption +
      E.field106

end Edge

section Weight

variable (p : ℕ) [Fact p.Prime]

theorem weight_le_weight {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v)
    (b : σ →₀ ℕ) : Finsupp.weight w b ≤ Finsupp.weight w' b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem weight_eq_sum_mul {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

omit [Fact p.Prime] in
theorem oneEq_le_addOne {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) :
    NSEq.oneEqPowOne p i v ≤ NSEq.addOneMul p v := by
  unfold NSEq.oneEqPowOne NSEq.addOneMul
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

private theorem le_weight_addOne {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (NSEq.addOneMul p) b := by
  have fn94 : 0 < NSEq.addOneMul p v :=
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [weight_eq_sum_mul]
  calc b v ≤ b v * NSEq.addOneMul p v := Nat.le_mul_of_pos_right _ fn94
    _ ≤ ∑ u, b u * NSEq.addOneMul p u :=
      Finset.single_le_sum (f := fun u => b u * NSEq.addOneMul p u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)

theorem imp_abs_weight_le_finite (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((le_weight_addOne p b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell

variable (p : ℕ) [Fact p.Prime] {s m : ℕ}

def AbsWeightOneEq (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
      w₀ ≤ Finsupp.weight (NSEq.addOneMul p) b + y * p ^ m

variable (l : ℕ)

omit [Fact p.Prime] in
theorem absWeight {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : AbsWeightOneEq p l y w₀ b) :
    AbsWeightOneEq p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem absWeight_add {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (NSEq.addOneMul p) b ≤ w₀) : AbsWeightOneEq p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ w₀ :=
      (weight_le_weight (oneEq_le_addOne p i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (NSEq.oneEqPowOne p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hl : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem add9 {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (NSEq.addOneMul p) b ≤ w₀) (hc : ¬ AbsWeightOneEq p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ AbsWeightOneEq p l y w₀ b ∧ ¬ AbsWeightOneEq p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, AbsWeightOneEq p l y w₀ b := ⟨_, absWeight_add p l hb⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex (absWeight_add p l hb), Nat.find_spec hex,
    Nat.find_min hex ?_⟩
  · by_contra h
    exact hc (absWeight p l (not_lt.1 h) (Nat.find_spec hex))
  · by_contra h
    exact hc (absWeight p l (by omega) (Nat.find_spec hex))

omit [Fact p.Prime] in
theorem le_mul_add_mul {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : AbsWeightOneEq p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have x2 (i : Fin s) : Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ (l + c) * p ^ m := by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (NSEq.oneEqPowOne p i) b : ℕ) : ℤ) ≤
        (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have x3 (v : Fin s × Fin m) :
      NSEq.addOneMul p v ≤ m * ∑ i, NSEq.oneEqPowOne p i v := by
    rw [show ∑ i, NSEq.oneEqPowOne p i v = p ^ ((v.2 : ℕ) + 1) by simp [NSEq.oneEqPowOne]]
    exact Nat.mul_le_mul_right _ v.2.isLt
  have hwt : Finsupp.weight (NSEq.addOneMul p) b ≤
      m * ∑ i, Finsupp.weight (NSEq.oneEqPowOne p i) b := by
    refine (weight_le_weight x3 b).trans_eq ?_
    simp only [weight_eq_sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : ∑ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => x2 i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (NSEq.addOneMul p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

end ExplicitBounds2.FactPrimeFieldCharPZero
