import Arithmetic.ExplicitBounds.NSMulDefLe.EqFbarMulMem
import Arithmetic.ExplicitBounds.NSMulDefLe.EqFbarInclOfMul
import Arithmetic.ExplicitBounds.NSMulDefLe.Lemmas
import Arithmetic.ExplicitBounds.NSAux.AbsAtomDepMap

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem mem_wtLE_dep_mul_add_mul {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : Alg K dep} (h₁ : P ∈ wtLE p dep K ω₁ a)
    (h₂ : P ∈ wtLE p dep K ω₂ b) : P ∈ wtLE p dep K ω (x * a + y * b) := mem_wtLE_dep_iff.2 fun m hm => by
  have e : ∀ m : Mon dep,
      wdeg p (fun l => x * ω₁ l + y * ω₂ l) m = x * wdeg p ω₁ m + y * wdeg p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [wdeg]
    | add a b ha hb => rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, ha, hb]; ring
    | single v c => simp only [wdeg, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (wdeg_le_wdeg2 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 h₂ m hm) hy

private theorem one_alg_mem_wtLE2 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : Alg K dep) ∈ wtLE p dep K ω x := by
  refine NSAux11.aux401 hx ?_
  simpa using pow_mem_wtLE_dep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem monotone_null2 {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Alg K fun _ : ι => n} :
    Monotone (Arithmetic2.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem mulAdd_add_one_mul {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    mulAddMulAdd n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ mulPow n k := by
  have h1 : ⌈(mulAddOneMulPow n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mulAddOneMulPow]
    push_cast
    ring
  have powerOf : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := powerOf 4 (by norm_num)
  have h3 := powerOf 3 (by norm_num)
  have h4 := powerOf 1 (by norm_num)
  have e : mulPow n k = 12 * ((n + 1) * k ^ 5) := by rw [mulPow, mulAddOneMulPow]; ring
  have h6 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [mulAddMulAdd, e, h6]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem eq_fbar_mem_wtLE (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {n2 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (tendstoAtTop : 0 < J)
    (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : Alg (ModP.Fbar p) fun _ : ι => n}
    (hP : P ∈ NSAux11.wtLEOneWtLE p n k (aevalGenPtEq p n ρ) τ γ (inclOfMapCastRingHom p n u g) i) :
    fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ P ∈
        wtLE p _ (ModP.Fbar p) (fn96 (s := s) n k τ) (mulAddMulAdd n k γ i) ∧
      powSubOne (s := s) p (ModP.Fbar p) n k hn τ (mulAddMulAdd n k γ i)
          (fn173 (s := s) p (ModP.Fbar p) n k τ P) ∈
        Arithmetic2.null p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u)
          (absInlEq19 (s := s) n k τ u) (addOneDiv k γ) (inclOfMapCastRingHomLtZeroPow (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h6, x2, coordIdxPowAddOneEvens⟩ := zero_le_and_mulDef hφ hn hnk tendstoAtTop hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h6 l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have h8 : 4 * (mulPow n k : ℝ) + 2 * k ≤ mulPowDef k := by exact_mod_cast coordIdxPowAddOneEvens
  have h9 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h10 : (0 : ℝ) ≤ mulPow n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n},
      F ∈ wtLE p _ _ (fn96 n k τ) a → G ∈ wtLE p _ _ (fn96 n k τ) b →
      powSubOne p _ n k hn τ (a + b) (F * G) =
        powSubOne p _ n k hn τ a F * powSubOne p _ n k hn τ b G := fun hF hG => by
    rw [powSubOne, mul_add]
    exact sumMem_add_mul_eq ((mem_wtLE_iff_mem _ _).1 hF) ((mem_wtLE_iff_mem _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n},
      F ∈ wtLE p _ _ 1 d → powSubOne p _ n k hn τ a F ∈ wtLE p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := sumMem_mem_wtLE_one (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ
  have cof : ∀ A ∈ wtLE p (fun _ : ι => n) (ModP.Fbar p) 1 k,
      Φ A ∈ wtLE p _ _ (fn96 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ wtLE p _ _ 1 (n * k) := fun A hA => by
    have h2 := eq_mem_wtLE_add (s := s) (φ := φ) k τ hn hA (mem_wtLE_dep_mul_add_mul
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h6 l).2.2)
      hA hA)
    refine ⟨NSAux11.aux401 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := x2 i hi
  have h11 : (n : ℝ) * k + mulAddMulAdd n k γ i ≤ mulPow n k := by exact_mod_cast d2
  have wt : Φ P ∈ wtLE p _ _ (fn96 n k τ) (mulAddMulAdd n k γ i) := by
    refine NSAux11.aux401 ?_ (eq_mem_wtLE_add k τ hn hP.1.1 (mem_wtLE_dep_mul_add_mul
      (Nat.cast_nonneg (mulAddOneMulPow n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h6 l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have h14 := NSAux11.aux401 h11 (dg (mulAddMulAdd n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [NSAux11.null_add_one_eq]
  refine Submodule.mem_sup_right ⟨⟨NSAux11.aux401 (by linarith) h14, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : powSubOne p _ n k hn τ (mulAddMulAdd n k γ i) (Φ P) ∈
        wtLE p _ _ (fn96 n k τ) (mulAddMulAdd n k γ i) :=
      (mem_wtLE_iff_mem _ _).2 fun a ha =>
        le_of_eq (sumMem_mem_restrictSupport2 ((mem_wtLE_iff_mem _ _).1 wt) ha)
    have h3 := sumMem_mem_wtLE_absInr (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * mulAddMulAdd n k γ i)
      (eq_mem_wtLE_absInr (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ oneDivMulAdd n k := by
      unfold oneDivMulAdd oneDivMulPowDef mulDefMulDef; positivity
    refine NSAux11.aux401 (by linarith) (mem_wtLE_dep_mul_add_mul
      (y := ∑ l, |absInlEq19 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |absInlEq19 (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [absInlEq19, fn96, absInrEqGtOne]; ring)
    · exact le_of_eq (by simp only [absInlEq19, fn96, absInrEqGtOne]; ring)
    · simpa only [fn96, absInrEqGtOne, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {inclOfMapCastRingHomLtZeroPow (s := s) p n g i f} ⊔
    Arithmetic2.relSpan p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u) ⊔
    Arithmetic2.null p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u)
      (absInlEq19 (s := s) n k τ u) (addOneDiv k γ) (inclOfMapCastRingHomLtZeroPow (s := s) p n g) i
  have s1 : Submodule.span _ {inclOfMapCastRingHomLtZeroPow (s := s) p n g i f} ⊔
      Arithmetic2.relSpan p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : Arithmetic2.null p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u)
      (absInlEq19 (s := s) n k τ u) (addOneDiv k γ) (inclOfMapCastRingHomLtZeroPow (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, eqGt5⟩ : ∃ Z : Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ powSubOne p _ n k hn τ (mulPow n k) (Φ X) ∈
        S * wtLE p _ _ 1 (2 * (mulPow n k : ℝ)) :=
    ⟨(S * wtLE p _ _ 1 (2 * (mulPow n k : ℝ))).comap
      (({ toFun := powSubOne p _ n k hn τ (mulPow n k)
          map_add' := sumMem_add_eq_sumMem_add_sumMem _
          map_smul' := sumMem_smul_eq_smul _ } : _ →ₗ[ModP.Fbar p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, x3, -⟩ := (hC.2.2 i hi).1 f
  have eq23 : ∀ j ≤ i, Arithmetic2.null p _ n k (aevalGenPtEq p n ρ) τ γ (inclOfMapCastRingHom p n u g) j *
      wtLE p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j x4 =>
      rw [NSAux11.null_add_one_eq, Submodule.sup_mul]
      refine sup_le (x4 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have le_mul_pow_mul_and := mulAdd_add_one_mul (n := n) hk (x2 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, mulPow n k = mulAddMulAdd n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * mulPow n k := by
        exact_mod_cast (show n * k + b ≤ 2 * mulPow n k by omega)
      have e := mul w (NSAux11.aux401 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [eqGt5, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (monotone_null2 hj hw))
        (NSAux11.aux401 hb' (dg b (cof A hA).2))
  have le24 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (eq23 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((eqGt5 _).2
        (mul_le_mul' s1 le_rfl (eq_fbar_inclOf_mul hn hnk ρ p hτ hi f du x3 hA).2))
    · exact (eqGt5 _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (eq_fbar_mul_mem hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, mulPow n k = mulAddMulAdd n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ mulPow n k := Nat.cast_le.2 (by omega)
  have h15 : (g i f : ℝ) ≤ k := Nat.cast_le.2 x3
  have e := mul wt (one_alg_mem_wtLE2 (Nat.cast_nonneg a))
  have e1 : powSubOne (ι := ι) (φ := φ) (s := s) p (ModP.Fbar p) n k hn τ a 1 =
      inrInlPowSub p _ n hn ^ a := by
    rw [inrInlPowSub, ← pow_mul]
    exact sumMem_eq_one_eq _
  rw [← ha, mul_one, e1] at e
  rw [eqGt5, e] at le24
  obtain ⟨α, β, γ', hα, hβ, hγ, h16⟩ := mem_wtLE_one_mul3 (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have h17 : inclOfMapCastRingHomLtZeroPow (ι := ι) (s := s) p n g i f =
      inclOf p _ _ (X (inrDefMulAdd ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [inclOfMapCastRingHomLtZeroPow, ltZeroInrInl, hi, ↓reduceDIte, map_X]
  rw [← h17] at h16
  have hb := aevalGen_eq_coeff_zero_pow_sub_one hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize powSubOne p (ModP.Fbar p) n k hn τ (mulAddMulAdd n k γ i) (Φ P) = T at le24 h14 ⊢
  rw [← mul_one T, h16, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul le24 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (NSAux11.wtLE_dep_mul_wtLE.trans (NSAux11.aux401
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (NSAux11.aux401 (by linarith) (mul_mem_wtLE_dep_add h14 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (NSAux11.aux401 (by linarith) (mul_mem_wtLE_dep_add h14 hγ))

end ExplicitBounds2.NSMulDefLe
