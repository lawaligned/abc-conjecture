import Arithmetic.ExplicitBounds.NSAddLePow.CoeffOneDiv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Polynomial

namespace NSCoeffTotalDegree

variable {σ : Type}

def CoeffTotalDegreeLe (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem CoeffTotalDegreeLe.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffTotalDegreeLe e p) (he : e ≤ e') :
    CoeffTotalDegreeLe e' p := fun i => (h i).trans he

theorem coeffTotal {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffTotalDegreeLe e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem coeffTotal_zero_mvPolynomial_pow (k : ℕ) : CoeffTotalDegreeLe 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem CoeffTotalDegreeLe.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeLe e p) (hq : CoeffTotalDegreeLe e q) :
    CoeffTotalDegreeLe e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem CoeffTotalDegreeLe.sub6 {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeLe e p) : CoeffTotalDegreeLe e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem CoeffTotalDegreeLe.aux36 {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeLe e p) (hq : CoeffTotalDegreeLe e q) :
    CoeffTotalDegreeLe e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.sub6

theorem CoeffTotalDegreeLe.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeLe e p)
    (hq : CoeffTotalDegreeLe f q) :
    CoeffTotalDegreeLe (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem coeffTotal_sum_mem {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeLe e (f i)) : CoeffTotalDegreeLe e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem coeffTotal_card_mul_prod {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeLe e (f i)) : CoeffTotalDegreeLe (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffTotal (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffTotalDegreeLe.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeLe e p) (k : ℕ) :
    CoeffTotalDegreeLe (k * e) (p ^ k) := by
  simpa using coeffTotal_card_mul_prod (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem mul_totalDegree_le_add {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem pow_totalDegree_le_mul {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_totalDegree_le_add _ _ ih hA i j

theorem coeffTotal_mul_charpoly {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : CoeffTotalDegreeLe (n * e) A.charpoly := by
  have h6 : ∀ i j, CoeffTotalDegreeLe e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine CoeffTotalDegreeLe.aux36 ?_ (coeffTotal (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (coeffTotal_zero_mvPolynomial_pow (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine coeffTotal_sum_mem _ _ fun p _ => ?_
  have hp : CoeffTotalDegreeLe (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using coeffTotal_card_mul_prod Finset.univ _ fun i _ => h6 (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.sub6

theorem natDegree_le3 {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem addOne_natDegree_le_and {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeLe δ g) : (addOneInv n g).natDegree ≤ n ∧
        CoeffTotalDegreeLe δ (addOneInv n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [addOneInv, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem eqGt_totalDegree_le {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeLe δ g)
    (i j : Fin n) :
    (eqGtOneAddOne n g i j).totalDegree ≤ δ := by
  simp only [eqGtOneAddOne, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem coeffTotal_hasseDeriv {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeLe δ g) (k : ℕ) :
    CoeffTotalDegreeLe δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem aevalEq_natDegree_le_and {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeLe δ g) (k : ℕ) :
    (aevalEqGtAddOne n k g).natDegree ≤ n ∧ CoeffTotalDegreeLe (n * ((n + 2) * δ)) (aevalEqGtAddOne n k g) := by
  refine ⟨natDegree_le3 _, coeffTotal_mul_charpoly _ fun i j => ?_⟩
  set M := eqGtOneAddOne n (addOneInv n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    eqGt_totalDegree_le (addOne_natDegree_le_and hg hc).2
  have hh := coeffTotal_hasseDeriv hc k
  have h6 : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans h6
  have := pow_totalDegree_le_mul M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem totalDegree_le_factorial_pow (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ fn111 n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [fn111]
  | succ n ih =>
    intro s hs
    simp only [fn111, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := addOne_natDegree_le_and hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := aevalEq_natDegree_le_and hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem powAdd_fin_imp_mvPolynomial (d : ℕ) :
    (powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CoeffTotalDegreeLe 1 (powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((coeffTotal_zero_mvPolynomial_pow d).mono (Nat.zero_le 1)).add (coeffTotal_sum_mem _ _ fun i _ => ?_)
  simpa using (coeffTotal (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (coeffTotal_zero_mvPolynomial_pow (σ := Fin d) i)

theorem sub_one_pow_mul_powAdd_fin_imp (d : ℕ) :
    ((-1) ^ d * (powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).natDegree ≤ d ∧ CoeffTotalDegreeLe 1 ((-1) ^ d *
          (powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)) := by
  have hX : CoeffTotalDegreeLe 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := coeffTotal_zero_mvPolynomial_pow (σ := Fin d) 0
    have h1 := coeffTotal_zero_mvPolynomial_pow (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.aux36 h1
  have hs : CoeffTotalDegreeLe 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := coeffTotal_zero_mvPolynomial_pow (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.sub6.pow d
  have h6 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (powAdd_fin_imp_mvPolynomial d).1 h6
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [powAddSum, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (coeffTotal_sum_mem _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeffTotal (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem totalDegree_le_factorial_pow2 (d : ℕ) :
    ∀ f ∈ addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [addSubOne, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact totalDegree_le_factorial_pow d 1 _ (powAdd_fin_imp_mvPolynomial d).1 (powAdd_fin_imp_mvPolynomial d).2 f hf
  · exact totalDegree_le_factorial_pow d 1 _ (sub_one_pow_mul_powAdd_fin_imp d).1 (sub_one_pow_mul_powAdd_fin_imp d).2 f hf

end NSCoeffTotalDegree
end ExplicitBounds2.NS393.NSAddLePow
