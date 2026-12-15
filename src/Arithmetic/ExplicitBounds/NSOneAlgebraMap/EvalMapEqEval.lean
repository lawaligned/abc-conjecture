import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Eval

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D

section Ring
variable {R : Type*} [CommRing R]

private theorem eval₂RingHomComp_eq_sum_mem (G : MvPolynomial (Fin 2) R) :
    eval₂RingHomComp G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [eval₂RingHomComp, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem eval₂RingHomComp_coeff_eq_sum (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (eval₂RingHomComp G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [eval₂RingHomComp_eq_sum_mem, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem zero_add_one_le {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem eval₂RingHomComp_map_eq_eval₂RingHomComp {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval₂RingHomComp (G.map f) = (eval₂RingHomComp G).map (mapRingHom f) := by
  simp only [eval₂RingHomComp]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem eval₂RingHomComp_natDegree_le_totalDegree (G : MvPolynomial (Fin 2) R) : (eval₂RingHomComp G).natDegree ≤ G.totalDegree := by
  rw [eval₂RingHomComp_eq_sum_mem]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := zero_add_one_le hd; omega)

theorem eval₂RingHomComp_coeff_natDegree_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((eval₂RingHomComp G).coeff j).natDegree ≤ δ - j := by
  rw [eval₂RingHomComp_coeff_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := zero_add_one_le hd; omega)
  · simp

private theorem sumMem_natDegree_le (δ : ℕ) (e : R) (p : R[X]) :
    (sumMemRange4 δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h6 : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have h8 : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k h6)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le h8))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem sum_mem_range_mul_pow_coeff_eq (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem sum_mem_range_mul_pow_degree_lt (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [sum_mem_range_mul_pow_coeff_eq, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem powEval_monic (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (powEval₂RingHomCompNatDegree δ e G).Monic :=
  monic_X_pow_add (sum_mem_range_mul_pow_degree_lt _ _)

theorem powEval_natDegree_eq_eval₂RingHomComp (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (powEval₂RingHomCompNatDegree δ e G).natDegree = (eval₂RingHomComp G).natDegree := by
  rw [powEval₂RingHomCompNatDegree, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact sum_mem_range_mul_pow_degree_lt _ _

theorem powEval_coeff_natDegree_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((powEval₂RingHomCompNatDegree δ e G).coeff i).natDegree ≤ δ * ((powEval₂RingHomCompNatDegree δ e G).natDegree - i) := by
  rw [powEval_natDegree_eq_eval₂RingHomComp, powEval₂RingHomCompNatDegree, coeff_add, coeff_X_pow, sum_mem_range_mul_pow_coeff_eq]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (sumMem_natDegree_le _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (sumMem_natDegree_le _ _ _)))).trans ?_
    have : (eval₂RingHomComp G).natDegree - i = ((eval₂RingHomComp G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem sumMem_eval₂_eq_pow {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (sumMemRange4 δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [sumMemRange4, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem eval₂RingHomComp_eval₂_eq {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (eval₂RingHomComp G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (eval₂RingHomComp G) = _
  rw [eval₂RingHomComp, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem mul_pow_add_sum {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem powEval_eval₂_eval₂RingHom_eval₂RingHomComp {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (eval₂RingHomComp G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (powEval₂RingHomCompNatDegree δ e G).eval₂ (eval₂RingHom g t) ((eval₂RingHomComp G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (eval₂RingHomComp G).natDegree) * (eval₂RingHomComp G).leadingCoeff.eval₂ g x ^ ((eval₂RingHomComp G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have h6 : ∀ j, ((eval₂RingHomComp G).coeff j).natDegree ≤ δ :=
    fun j => (eval₂RingHomComp_coeff_natDegree_le hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (sumMemRange4 δ e ((eval₂RingHomComp G).coeff j)).eval₂ g t =
      t ^ δ * ((eval₂RingHomComp G).coeff j).eval₂ g x :=
    fun j => sumMem_eval₂_eq_pow g e (h6 j) ht
  have hsN : (sumMemRange4 δ e (eval₂RingHomComp G).leadingCoeff).eval₂ g t =
      t ^ δ * (eval₂RingHomComp G).leadingCoeff.eval₂ g x :=
    sumMem_eval₂_eq_pow g e (h6 _) ht
  rw [← eval₂RingHomComp_eval₂_eq, eval₂_eq_sum_range (p := eval₂RingHomComp G), Finset.sum_range_succ, powEval₂RingHomCompNatDegree]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact mul_pow_add_sum hN (t ^ δ) _ y (fun j => ((eval₂RingHomComp G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem value2_eval₂RingHomComp_eval₂_comp {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (eval₂RingHomComp G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    value2 φ t ((eval₂RingHomComp G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (powEval₂RingHomCompNatDegree δ (e : 𝓞 K) G₀) =
      t ^ (δ * (eval₂RingHomComp G₀).natDegree) * (eval₂RingHomComp G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((eval₂RingHomComp G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact powEval_eval₂_eval₂RingHom_eval₂RingHomComp _ G₀ hδ hN _ x y t hte

end ExplicitBounds2.NSOneAlgebraMap
