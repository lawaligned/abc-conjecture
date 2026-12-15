import Arithmetic.V.FieldCharImpAlgOfSize.AbsInlEq
import Arithmetic.ExplicitBounds.NSDominates.LogMaxSmulLeLogPlus
import Arithmetic.V.EffectiveForm.AlgOfSize
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

namespace ExplicitBounds2.NSAddCardAdd.NSImpDivDegree

open Arithmetic2 Arithmetic2.V
open MvPolynomial Arithmetic2.V.FieldCharImpAlgOfSize Arithmetic2.V.FieldCharImpAlgOfSize.NSAbsInlEq2

section Sec145

variable {G : ℕ → ℕ}

theorem lt6 (hG : EffectiveForm.And3 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem pow_le_pow3 (hG : EffectiveForm.And3 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (lt6 hG b).le) h b

theorem le_pow7 (hG : EffectiveForm.And3 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (lt6 hG _))

theorem le_pow13 (hG : EffectiveForm.And3 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (pow_le_pow3 hG h b)

theorem add_le_pow_add (hG : EffectiveForm.And3 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem add_le_add6 (hG : EffectiveForm.And3 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (add_le_pow_add hG (le_pow13 hG hx (le_max_left i j))
    (le_pow13 hG hy (le_max_right i j))).1

theorem le_add14 (hG : EffectiveForm.And3 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (add_le_pow_add hG (le_pow13 hG hx (le_max_left i j))
    (le_pow13 hG hy (le_max_right i j))).2.1

theorem pow_le_pow4 (hG : EffectiveForm.And3 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (add_le_pow_add hG (le_pow13 hG hx (le_max_left i j))
    (le_pow13 hG hy (le_max_right i j))).2.2

theorem factorial_le_pow_add_one (hG : EffectiveForm.And3 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (add_le_pow_add hG hx hx).2.2

theorem le119 (hG : EffectiveForm.And3 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem pow_le_jump4 (hG : EffectiveForm.And3 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ EffectiveForm.jump G b :=
  pow_le_pow3 hG (hi.trans (le_pow7 hG 99 b)) b

end Sec145

section Norms

variable {σ τ : Type*}

def sumMemSupportCoeffNatAbs2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem sumMem_eq_sum_mem_coeff3 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sumMemSupportCoeffNatAbs2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem sumMem_add_le_sumMem_add_sumMem3 (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (P + Q) ≤ sumMemSupportCoeffNatAbs2 P + sumMemSupportCoeffNatAbs2 Q := by
  classical
  rw [sumMem_eq_sum_mem_coeff3 support_add,
    sumMem_eq_sum_mem_coeff3 (Finset.subset_union_left (s₂ := Q.support)),
    sumMem_eq_sum_mem_coeff3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem sumMem_sub_eq_sumMem3 (P : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs2 (-P) = sumMemSupportCoeffNatAbs2 P := by
  simp [sumMemSupportCoeffNatAbs2, support_neg]

theorem sumMem_sub_le_sumMem2 (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (P - Q) ≤ sumMemSupportCoeffNatAbs2 P + sumMemSupportCoeffNatAbs2 Q := by
  rw [sub_eq_add_neg, ← sumMem_sub_eq_sumMem3 Q]
  exact sumMem_add_le_sumMem_add_sumMem3 P (-Q)

theorem sumMem_sum_mem_le_sum_mem_sumMem {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupportCoeffNatAbs2 (f i) :=
  Finset.le_sum_of_subadditive sumMemSupportCoeffNatAbs2 (by simp [sumMemSupportCoeffNatAbs2]) sumMem_add_le_sumMem_add_sumMem3 s f

theorem sumMem_monomial_le_natAbs (a : σ →₀ ℕ) (c : ℤ) : sumMemSupportCoeffNatAbs2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [sumMem_eq_sum_mem_coeff3 support_monomial_subset]
  simp [coeff_monomial]

theorem sumMem_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (monomial a c * Q) ≤ c.natAbs * sumMemSupportCoeffNatAbs2 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact sumMem_monomial_le_natAbs _ _

theorem sumMem_mul_le_sumMem_mul_sumMem2 (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (P * Q) ≤ sumMemSupportCoeffNatAbs2 P * sumMemSupportCoeffNatAbs2 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans ((Finset.sum_le_sum fun a _ =>
    sumMem_monomial_mul_le _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem sumMem_rename_le_sumMem2 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (rename f P) ≤ sumMemSupportCoeffNatAbs2 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact sumMem_monomial_le_natAbs _ _

theorem sumMem_pow_mvPolynomial_le (i : σ) (m : ℕ) : sumMemSupportCoeffNatAbs2 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact sumMem_monomial_le_natAbs _ _

theorem sumMem_mvPolynomial_le_one (i : σ) : sumMemSupportCoeffNatAbs2 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using sumMem_pow_mvPolynomial_le i 1

section Struct23

variable {ν : Type*}

private theorem mul_totalDegree_le_add_and_sumMem_mul {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ sumMemSupportCoeffNatAbs2 Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ sumMemSupportCoeffNatAbs2 (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (sumMem_mul_le_sumMem_mul_sumMem2 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem add_totalDegree_le_max {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ sumMemSupportCoeffNatAbs2 Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ sumMemSupportCoeffNatAbs2 (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (sumMem_add_le_sumMem_add_sumMem3 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem sub_totalDegree_le_max {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ sumMemSupportCoeffNatAbs2 Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ sumMemSupportCoeffNatAbs2 (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (sumMem_sub_le_sumMem2 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem pow_mvPolynomial_totalDegree_le (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ sumMemSupportCoeffNatAbs2 (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, sumMem_pow_mvPolynomial_le i m⟩

private theorem mvPolynomial_totalDegree_le_one_and_sumMem (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ sumMemSupportCoeffNatAbs2 (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using pow_mvPolynomial_totalDegree_le i 1

private theorem rename_totalDegree_le_and {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs2 P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs2 (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (sumMem_rename_le_sumMem2 f P).trans hP.2⟩

end Struct23

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem bounded2_3 {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ sumMemSupportCoeffNatAbs2 P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : EffectiveForm.Bounded2 g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem bounded2_add_one_absInl (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h6 : a + E ≤ g)
    (hκ : κ ≤ g) (h8 : ∀ i, (mon i).degree = κ) (hden : EffectiveForm.Bounded2 g den)
    (hnum : ∀ l, EffectiveForm.Bounded2 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    EffectiveForm.Bounded2 (g + 1) (absInlEq10 den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have h9 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      sumMemSupportCoeffNatAbs2 (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (h8 i).le, sumMem_monomial_le_natAbs _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact bounded2_3 (sub_totalDegree_le_max (mul_totalDegree_le_add_and_sumMem_mul (rename_totalDegree_le_and _ hden) (mvPolynomial_totalDegree_le_one_and_sumMem _))
      (rename_totalDegree_le_and _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact bounded2_3 (sub_totalDegree_le_max (mvPolynomial_totalDegree_le_one_and_sumMem _) (mul_totalDegree_le_add_and_sumMem_mul (mvPolynomial_totalDegree_le_one_and_sumMem _)
        (rename_totalDegree_le_and _ hden))) (by omega) (by omega)
    · exact bounded2_3 (sub_totalDegree_le_max (mvPolynomial_totalDegree_le_one_and_sumMem _) (mul_totalDegree_le_add_and_sumMem_mul (pow_mvPolynomial_totalDegree_le _ a)
        (pow_mvPolynomial_totalDegree_le _ E))) (by omega) (by omega)
  · exact bounded2_3 (sub_totalDegree_le_max (mvPolynomial_totalDegree_le_one_and_sumMem _) (add_totalDegree_le_max
      (mul_totalDegree_le_add_and_sumMem_mul (mvPolynomial_totalDegree_le_one_and_sumMem _) (rename_totalDegree_le_and _ (hmo i))) (mul_totalDegree_le_add_and_sumMem_mul (mvPolynomial_totalDegree_le_one_and_sumMem _) (mvPolynomial_totalDegree_le_one_and_sumMem _))))
      (by omega) (by omega)

end Relations

abbrev ImpDivDegree (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_imp_div_degree (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem add_mul_sum_mem (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have h6 : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h8 : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h8]
        ring

section Balancing

open _root_.NumberField Module

theorem ne_zero_and_mul_and (f3 : NSDominates.FieldCharImpAlgOfSize.FieldNumberFieldIdeal) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      NSFactPrimeField.logMaxOne (ζ * D) ≤ NSFactPrimeField.logMaxOne D + 2 * finrank ℚ F * NSFactPrimeField.oneAddLog4 F ∧
      finrank ℚ F * (NSFactPrimeField.logMaxOne D - 2 * finrank ℚ F * NSFactPrimeField.oneAddLog4 F) ≤
        Arithmetic2.logPlus (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with h6
  have x2 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [h6, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => NSFactPrimeField.logMaxOne D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, x2,
      ← NSDominates.FieldCharImpAlgOfSize.logPlus_norm_eq_sum_infinitePlace_mult_mul D hD]
    have := NSDominates.FieldCharImpAlgOfSize.logPlus_norm_le_finrank_mul_logMax D
    linarith
  obtain ⟨ζ, -, h8, hζ⟩ := f3 F ⊤ top_ne_bot t hsum
  have h9 : 1 ≤ NSFactPrimeField.oneAddLog4 F := one_le_oneAdd3 F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast h8
  have h10 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      NSFactPrimeField.logMaxOne D - 2 * d * NSFactPrimeField.oneAddLog4 F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ NSFactPrimeField.logMaxOne D + 2 * d * NSFactPrimeField.oneAddLog4 F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [h10]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h11 : ζ * D ≠ 0 := mul_ne_zero h8 hD
  refine ⟨ζ, h8, ?_, ?_⟩
  · have hL : 0 ≤ NSFactPrimeField.logMaxOne D + 2 * d * NSFactPrimeField.oneAddLog4 F := by
      have := zero_le_logMax2 D
      positivity
    refine (NSDominates.FieldCharImpAlgOfSize.logMax_le_iff_infinitePlace_le_exp _ hL).mpr fun w => ?_
    have h14 : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h11
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr h14)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [NSDominates.FieldCharImpAlgOfSize.logPlus_norm_eq_sum_infinitePlace_mult_mul _ h11]
    calc d * (NSFactPrimeField.logMaxOne D - 2 * d * NSFactPrimeField.oneAddLog4 F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (NSFactPrimeField.logMaxOne D - 2 * d * NSFactPrimeField.oneAddLog4 F) := by
          rw [← Finset.sum_mul, x2]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem one_le_and_le (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end ExplicitBounds2.NSAddCardAdd.NSImpDivDegree
