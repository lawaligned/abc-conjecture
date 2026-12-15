import Arithmetic.ExplicitBounds.NSDominates.LogMaxSmulLeLogPlus

section

noncomputable section
namespace Arithmetic2.V.FieldCharImpAlgOfSize.NSEqGtEval
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module

section Integers

theorem zero_le_logPlus2 (a : ℤ) : 0 ≤ Arithmetic2.logPlus a := Real.log_nonneg (le_max_left _ _)

theorem logPlus_mul_le_logPlus_add_logPlus (a b : ℤ) : Arithmetic2.logPlus (a * b) ≤ Arithmetic2.logPlus a + Arithmetic2.logPlus b := by
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem logPlus_eq_log_abs2 {a : ℤ} (ha : a ≠ 0) : Arithmetic2.logPlus a = Real.log |(a : ℝ)| := by
  unfold Arithmetic2.logPlus
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem logPlus_mul_eq_logPlus {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : Arithmetic2.logPlus (a * b) = Arithmetic2.logPlus a + Arithmetic2.logPlus b := by
  rw [logPlus_eq_log_abs2 ha, logPlus_eq_log_abs2 hb, logPlus_eq_log_abs2 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem logPlus_pow_eq_mul {a : ℤ} (ha : a ≠ 0) (m : ℕ) : Arithmetic2.logPlus (a ^ m) = m * Arithmetic2.logPlus a := by
  induction m with
  | zero => simp [Arithmetic2.logPlus]
  | succ m ih =>
    rw [pow_succ, logPlus_mul_eq_logPlus (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section Sec86
variable (field133 : ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FieldNumberFieldOneLeOneAdd) {F : Type} [Field F] [NumberField F]
include field133

theorem logMax_mul_le_logMax_add_logMax (x y : 𝓞 F) : NSFactPrimeField.logMaxOne (x * y) ≤ NSFactPrimeField.logMaxOne x + NSFactPrimeField.logMaxOne y := ((field133 F).2 x y).1

theorem logMax_add_le_max_logMax_add_one (x y : 𝓞 F) : NSFactPrimeField.logMaxOne (x + y) ≤ max (NSFactPrimeField.logMaxOne x) (NSFactPrimeField.logMaxOne y) + 1 := ((field133 F).2 x y).2.1

theorem logMax_sub_eq_logMax (x : 𝓞 F) : NSFactPrimeField.logMaxOne (-x) = NSFactPrimeField.logMaxOne x := ((field133 F).2 x x).2.2.1

theorem zero_le_logMax3 (x : 𝓞 F) : 0 ≤ NSFactPrimeField.logMaxOne x := ((field133 F).2 x x).2.2.2.1

theorem logMax_le_logMax_mul_add_finrank_sub (x y : 𝓞 F) (hy : y ≠ 0) : NSFactPrimeField.logMaxOne x ≤ NSFactPrimeField.logMaxOne (x * y) + ((finrank ℚ F : ℝ) - 1) * NSFactPrimeField.logMaxOne y :=
  ((field133 F).2 x y).2.2.2.2.1 hy

theorem logPlus_norm_le_finrank_mul_logMax (x : 𝓞 F) : Arithmetic2.logPlus (Algebra.norm ℤ x) ≤ finrank ℚ F * NSFactPrimeField.logMaxOne x := ((field133 F).2 x x).2.2.2.2.2.2.1

theorem logPlus_norm_eq_sum (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic2.logPlus (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((field133 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem logMax_le_iff_infinitePlace_le_exp (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : NSFactPrimeField.logMaxOne x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((field133 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem logMax_eq_logPlus (m : ℤ) : NSFactPrimeField.logMaxOne (m : 𝓞 F) = Arithmetic2.logPlus m := ((field133 F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem logMax_one_eq_zero : NSFactPrimeField.logMaxOne (1 : 𝓞 F) = 0 := by
  have := logMax_eq_logPlus field133 (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [Arithmetic2.logPlus]

theorem logMax_zero_eq_zero : NSFactPrimeField.logMaxOne (0 : 𝓞 F) = 0 := by
  have := logMax_eq_logPlus field133 (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [Arithmetic2.logPlus]

theorem logMax_pow_le_mul_logMax (x : 𝓞 F) (m : ℕ) : NSFactPrimeField.logMaxOne (x ^ m) ≤ m * NSFactPrimeField.logMaxOne x := by
  induction m with
  | zero => simp [logMax_one_eq_zero field133]
  | succ m ih =>
    rw [pow_succ]
    have := logMax_mul_le_logMax_add_logMax field133 (x ^ m) x
    push_cast
    linarith

theorem logMax_prod_mem_le_sum_mem_logMax {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : NSFactPrimeField.logMaxOne (∏ i ∈ s, f i) ≤ ∑ i ∈ s, NSFactPrimeField.logMaxOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logMax_one_eq_zero field133]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := logMax_mul_le_logMax_add_logMax field133 (f a) (∏ i ∈ s, f i)
    linarith

theorem logMax_sum_mem_le_add_card {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, NSFactPrimeField.logMaxOne (f i) ≤ B) :
    NSFactPrimeField.logMaxOne (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logMax_zero_eq_zero field133, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := logMax_add_le_max_logMax_add_one field133 (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (NSFactPrimeField.logMaxOne (f a)) (NSFactPrimeField.logMaxOne (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem logMax_det_le_mul_add {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, NSFactPrimeField.logMaxOne (A b i) ≤ B) : NSFactPrimeField.logMaxOne A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have arg18 : ∀ π : Equiv.Perm μ, NSFactPrimeField.logMaxOne (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have h6 : NSFactPrimeField.logMaxOne (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (logMax_prod_mem_le_sum_mem_logMax field133 _ _).trans ?_
      calc ∑ i, NSFactPrimeField.logMaxOne (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact h6
    · rw [hs, Units.neg_smul, one_smul, logMax_sub_eq_logMax field133]; exact h6
  have := logMax_sum_mem_le_add_card field133 Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => arg18 π
  simpa [Fintype.card_perm] using this

theorem logMax_eval_monomial_one {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, NSFactPrimeField.logMaxOne (f s) ≤ Y) :
    NSFactPrimeField.logMaxOne (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (logMax_prod_mem_le_sum_mem_logMax field133 _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (logMax_pow_le_mul_logMax field133 _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem eq_zero32 {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, NSFactPrimeField.logMaxOne (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra h6
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp h6
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), logMax_zero_eq_zero field133]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end Sec86

section Sec47
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem eq_gt_eval₂HomMapAlgebraMapEqGt_eq (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : WittPt p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (ExplicitBounds2.NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den) = (ExplicitBounds2.NSEq.eval₂HomMapAlgebraMap p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [ExplicitBounds2.NSEq.eval₂HomMapAlgebraMapEqGt, map_pow]
  congr 1
  have key : ∀ W : WittVector p (ExplicitBounds2.NSEq.AlgEqGt K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (ExplicitBounds2.NSEq.AlgEqGt K n (α ⊕ β)))) (fun a => genPt p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, genPt, ev, hn]
    exact aeval_X _ _

end Sec47

end Arithmetic2.V.FieldCharImpAlgOfSize.NSEqGtEval
