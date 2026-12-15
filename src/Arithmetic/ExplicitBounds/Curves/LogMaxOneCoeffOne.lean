import Arithmetic.ExplicitBounds.Curves.MapAlgebraMapAbbrev
import Arithmetic.ExplicitBounds.CoeffOneAddCasesMotive
import Arithmetic.ExplicitBounds.SumMemSupportCoeffTheorem

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

section
variable {F : Type} [Field F] [NumberField F]

def LeTheoremZero (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((coeffOneCoeff P e : 𝓞 F) : F)
    ≤ B

private theorem LeTheoremZero.zero_le29 {P : (𝓞 F)[X][X]} {B : ℝ} (h : LeTheoremZero P B) :
    0 ≤ B :=
  (zero_le11 _).trans (h (0, 0))

private theorem mul_le_mul4 {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (mul_le_mul2 _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, eq165, mul_comm]
  gcongr

private theorem sum_mem_antidiagonal_le {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (sum_mem_le_card _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem LeTheoremZero.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : LeTheoremZero P B) (hB : B ≤ B') :
    LeTheoremZero P B' :=
  fun e => (h e).trans hB

theorem LeTheoremZero.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : LeTheoremZero P B) (hQ :
    LeTheoremZero Q C) :
    LeTheoremZero (P + Q) (B + C) := fun e => by
  rw [coeffOne_add_eq_coeffOne]
  exact (add_le_add4 _ _).trans (add_le_add (hP e) (hQ e))

theorem LeTheoremZero.sub6 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : LeTheoremZero P B) : LeTheoremZero
    (-P) B := fun e => by
  rw [coeffOne_sub_eq_sub, sub_eq]
  exact hP e

theorem LeTheoremZero.aux36 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : LeTheoremZero P B) (hQ :
    LeTheoremZero Q C) :
    LeTheoremZero (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.sub6

theorem LeTheoremZero.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (n2 : NatDegreeLeAnd A T P) (hP :
    LeTheoremZero P B)
    (hQ : LeTheoremZero Q C) : LeTheoremZero (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.zero_le29 hQ.zero_le29
  simp only [coeffOneCoeff, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine sum_mem_antidiagonal_le (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (n2.1.trans_lt hx)]) fun x _ => ?_
  refine sum_mem_antidiagonal_le hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((n2.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (mul_le_mul2 _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (zero_le11 _) hP.zero_le29)

theorem LeTheoremZero.derivative2 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (n2 : NatDegreeLeAnd A T P) (hP
    : LeTheoremZero P B) :
    LeTheoremZero (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [coeffOneCoeff, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (mul_le_mul4 _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.zero_le29)
  · simp [coeff_eq_zero_of_natDegree_lt (n2.1.trans_lt hi), zero_eq_zero3,
      mul_nonneg (Nat.cast_nonneg A) hP.zero_le29]

theorem LeTheoremZero.aux13 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (n2 : NatDegreeLeAnd A T P)
    (hP : LeTheoremZero P B) :
    LeTheoremZero (aux13 P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [coeffOneCoeff, aux_coeff_eq_derivative, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (mul_le_mul4 _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.zero_le29)
  · simp [coeff_eq_zero_of_natDegree_lt ((n2.2 i).trans_lt hj), zero_eq_zero3,
      mul_nonneg (Nat.cast_nonneg T) hP.zero_le29]

private theorem leTheorem_monomialOne_one (e : ℕ × ℕ) :
    LeTheoremZero (monomialOneMonomial e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [coeffOne_monomialOne_eq_one]
  split_ifs <;> simp [one_eq_one, zero_eq_zero3]

private theorem leTheorem_mapAeval_exp {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : MonicNatDegree_eqNatDegree a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    LeTheoremZero (mapAevalOne G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [coeffOne_mapAeval_eq_sum, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (le_and_zero_add hG hm.1).2
    have h' := (le_and_zero_add hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (sum_mem_le_card _ _ fun m _ => le_exp (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem mul_add_one_mul {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem add_one_mul_add {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def mulAddOne2 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem log_max_one_coeffOne :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      MonicNatDegree_eqNatDegree a N finBoolCubeAdd → (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((coeffOneAddCasesMotiveEqGt a N (mapAevalOne finBoolCubeAdd) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (mulAddOne2 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((coeffOneAddCasesMotive a N (mapAevalOne finBoolCubeAdd) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (mulAddOne2 a N)) := by
  intro a N F _ _ finBoolCubeAdd Λ hΛ hG x2
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (mulAddOne2 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [mulAddOne2, n, m]
  have h6 : ∀ x : 𝓞 F, house (x : F) ≤ mulAddOne2 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (mulAddOne2 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ mulAddOne2 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [mulAddOne2])
    refine log_max_one_le2 (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have n2 := natDegree_mul_mapAeval hG
  have x3 := leTheorem_mapAeval_exp hG x2
  have hg := x3.derivative2 n2
  have ht := x3.aux13 n2
  have x4 := n2.derivative2
  have x5 := n2.aux13
  have hk : ∀ k, NatDegreeLeAnd N (a * N) (monomialOneMonomial (symmOneSymm (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (natDegree_one_monomialOne _).mono ((symmOne_one_le_and k).1.trans (Nat.sub_le _ _))
      (symmOne_one_le_and k).2
  have hu := fun k => leTheorem_monomialOne_one (F := F) (symmOneSymm (N - 1) (a * N) k)
  have h8 : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      LeTheoremZero P ((n + 1) * (m + 1) * (c * E)) →
      LeTheoremZero P (mulAddOne2 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ add_one_mul_add hn hm hc hE)
  refine ⟨fun o c => h6 _ ?_, fun o c => h6 _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [coeffOneAddCasesMotiveEqGt, Fin.addCases_left, derivativeMulSub, derivativeMulAux]
      have x6 := (hg.mul x4 ((hu c).aux13 (hk c))).aux36
        (ht.mul x5 ((hu c).derivative2 (hk c)))
      have x7 := (hg.mul x4 (hg.aux13 x4)).aux36 (ht.mul x5 (hg.derivative2 x4))
      refine ((hg.mul x4 x6).aux36 ((hu c).mul (hk c) x7)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (mul_add_one_mul hn hm E)
    | right c =>
      simp only [coeffOneAddCasesMotiveEqGt, Fin.addCases_right]
      exact h8 (c := 1) (by linarith)
        ((x3.mul n2 (leTheorem_monomialOne_one _)).sub6.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [coeffOneAddCasesMotive, Fin.addCases_left]
      exact h8 (c := 1) (by linarith) (((hu c).mul (hk c) x3).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [coeffOneAddCasesMotive, Fin.addCases_right]
      exact h8 (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end ExplicitBounds2.Curves
