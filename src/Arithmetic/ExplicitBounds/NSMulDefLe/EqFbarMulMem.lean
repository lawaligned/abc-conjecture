import Arithmetic.ExplicitBounds.NSMulDefLe.MemWtLEIffMem
import Arithmetic.ExplicitBounds.NSMulDefLe.EqMemWtLEAdd
import Arithmetic.ExplicitBounds.NSMulDefLe.AevalGenEqInlCoeff
import Arithmetic.ExplicitBounds.NSMulDefLe.AevalOneFbarAevalGenEq
import Arithmetic.ExplicitBounds.IsWeightedHomogeneousOneEqWittMulPow
import Arithmetic.CoreLib.JetTheory.OneVariableImp

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem wtLE2 {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    wtLE p dep K ω x ≤ wtLE p dep K ω y :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem mem14 {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem varWt_mul_pow_eq {L : Type} (v : VarT fun _ : L => m + 1) :
    varWt p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [varWt]
  field_simp
  ring

private theorem varWt_eq_pow_one {L : Type} (v : VarT fun _ : L => m + 1) :
    varWt p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (varWt_mul_pow_eq v)

omit [Fact p.Prime] in
private theorem wdeg_eq_gt_eq_mul_wdeg_one {L : Type} {dep : L → ℕ} (c : ℝ) (a : Mon dep) :
    wdeg p (fun _ => c) a = c * wdeg p 1 a := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem wdeg_add_one_mul (a : Mon fun _ : UnitFinAbbrev ι φ s => m + 1) :
    wdeg p (fn96 (m + 1) k τ) a * (p : ℝ) ^ m = weightVarTEqGtEq p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg, weightVarTEqGtEq]
  | add a b ha hb => rw [wdeg_add_eq_wdeg_add_wdeg, add_mul, ha, hb, weightVarTEqGtEq, weightVarTEqGtEq,
      weightVarTEqGtEq, map_add, Nat.cast_add]
  | single v c =>
    have e : fn96 (m + 1) k τ v.1.1 = absInlEqGtMulDef (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [fn96, absInlEqGtMulDef]
    rw [NSEq30.wdeg_single_eq_mul_one_mul_varWt, weightVarTEqGtEq, Finsupp.weight_single, mul_assoc, mul_assoc,
      varWt_mul_pow_eq, e, smul_eq_mul]
    push_cast
    rfl

private theorem mem_abs_add_one {N : ℕ} {F : Alg K fun _ : UnitFinAbbrev ι φ s => m + 1} :
    F ∈ abs2 p K (m + 1) k τ N ↔ F ∈ wtLE p _ K (fn96 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change weightVarTEqGtEq p (m + 1) k τ a ≤ N ↔ wdeg p _ a ≤ _
  rw [le_div_iff₀ hp, wdeg_add_one_mul, Nat.cast_le]

omit [Fact p.Prime] in
private theorem aevalOne_add_one_succ_pos {N : ℕ} {T : Alg K fun _ : UnitFinAbbrev ι φ s => m + 1}
    (h : T ∈ restrictSupportAbsWeightVar p K (m + 1) k τ N) :
    aevalOne K (m + 1) m.succ_pos T ∈ abs2 p K (m + 1) k τ N := by
  classical
  have key := (NSAux32.eqCarrierEqAbsMem K fun v : VarT (fun _ : UnitFinAbbrev ι φ s => m + 1) =>
      ((absInlEqGtMulDef (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_mem4 (NSAux32.mem_eqCarrier_zero3 _)
    (fun v => ((absInlEqGtMulDef (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => aevalOne K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [aevalOne, aeval_X]
      split_ifs
      · exact NSAux32.monotone_eqCarrier4 _ (Int.natCast_nonneg _) (NSAux32.RFiltration.one _)
      · exact NSAux32.mem_eqCarrier _ v)
    fun a ha => by rw [NSAux32.weight_eq_eq_weight]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => aevalOne K (m + 1) m.succ_pos (X v)) T =
      aevalOne K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 (e ▸ key) a ha
  rw [NSAux32.weight_eq_eq_weight] at this
  exact Int.ofNat_le.1 this

private theorem mulDef_le_add_one_mul_pow (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    mulDefSupEq n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [mulDefSupEq, Nat.ceil_le, mulAddOneMulPow]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem supEq_le_mul {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : supEqGtWeightDef w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def elimEqGt10 (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def genPtInlMul (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    WittPt p κ (Alg K fun _ : κ ⊕ κ => m + 1) :=
  fun i => genPt p _ K (.inl i) * genPt p _ K (.inr i)

private theorem isWeightedHomogeneous_varT_eq_gt (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : VarT (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * varWt p v)
      ((genPtInlMul p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(genPt p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (genPt p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : VarT fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [genPt, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [genPtInlMul, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => ExplicitBounds2.eq_zero_of_sum_mem p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : VarT (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * varWt p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(genPt p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (genPt p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : VarT (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * varWt p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (varWt_eq_pow_one (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : VarT fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem isWeightedHomogeneous_varT_eq_gt_add_one_eq (ω : κ ⊕ κ → ℝ)
    (a : Mon fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : VarT (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * varWt p v)
      (ev K _ (genPtInlMul p K m κ) (monomial a 1))
      (wdeg p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, eq_one_coeff_one]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (isWeightedHomogeneous_varT_eq_gt (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, varWt_eq_pow_one]

private theorem elim_eq_gt_map {b : WittPt p κ (Alg K fun _ : UnitFinAbbrev ι φ s => m + 1)}
    {r : WittPt p (FinSectionVariable κ φ s) (Alg K fun _ : UnitFinAbbrev ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ abs2 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : Mon (fun _ : UnitFinAbbrev ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = inrInlDef ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ restrictSupportAbsWeightVar p K (m + 1) k τ (e i * p ^ j))
    (a : Mon fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : Alg K fun _ : UnitFinAbbrev ι φ s => m + 1)
      (a' : Mon fun _ : FinSectionVariable κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (aevalOne K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        aevalOne K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ restrictSupportAbsWeightVar p K (m + 1) k τ N ∧
      wdeg p 1 a' = wdeg p (elimEqGt10 κ) a ∧ (N : ℝ) ≤ c * wdeg p 1 a * (p : ℝ) ^ m ∧
      β ∈ wtLE p _ K (fn96 (m + 1) k τ) (m * wdeg p 1 a) ∧
      β ∈ wtLE p _ K 1 (m * wdeg p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : UnitFinAbbrev ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : Alg K fun _ : UnitFinAbbrev ι φ s => m + 1) ∈ wtLE p _ K ω x := fun ω x hx => by
    have h := pow_mem_wtLE_dep (Q := (0 : Alg K fun _ : UnitFinAbbrev ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact wtLE2 hx h
  have one' : ev K (fun _ : FinSectionVariable κ φ s => m + 1) r (monomial 0 1) ∈
      restrictSupportAbsWeightVar p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : Mon fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [wdeg], by simp [wdeg], one _ (by simp [wdeg]),
      one _ (by simp [wdeg])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, h6, h8, h9, h10⟩ := hx
    obtain ⟨N', β', a'', f1, f2, x2, x3, h11, h14⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, fn94, rfl⟩ := eq_add2 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 fn94))
    · rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, h6, x2]
    · rw [wdeg_add_eq_wdeg_add_wdeg, Nat.cast_add]
      linarith
    · rw [wdeg_add_eq_wdeg_add_wdeg, mul_add]
      exact mul_mem_wtLE_dep_add h9 h11
    · rw [wdeg_add_eq_wdeg_add_wdeg, mul_add]
      exact mul_mem_wtLE_dep_add h10 h14
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := varWt_mul_pow_eq (p := p) v
    have h0 := (zero_lt_varWt (p := p) v).le
    simp only [NSEq30.wdeg_single_eq_mul_one_mul_varWt v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : Alg K fun _ : κ ⊕ κ => m + 1) = X v from rfl, eq_one_coeff_one]
    generalize fn94 : varWt p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_abs_add_one.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [wdeg, elimEqGt10],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_wtLE_dep_iff.2 fun z hz => le_trans (le_of_eq ?_) (mem_wtLE_dep_iff.1 h1 z hz)⟩
      simp only [wdeg, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : VarT fun _ : FinSectionVariable κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have h15 : ev K (fun _ : FinSectionVariable κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : Alg K fun _ : FinSectionVariable κ φ s => m + 1) =
          X w from rfl, eq_one_coeff_one, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [h15, mul_one]; rfl, h15 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [NSEq30.wdeg_single_eq_mul_one_mul_varWt, ← fn94]
        simp [elimEqGt10, varWt, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem eq_fbar_mul_mem (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : Alg (ModP.Fbar p) fun _ : ι => n}
    (hc : c ∈ Arithmetic2.relSpan p (ModP.Fbar p) n k (aevalGenPtEq p n ρ)) {A : Alg
      (ModP.Fbar p) fun _ : ι => n}
    (hA : A ∈ wtLE p _ (ModP.Fbar p) 1 k) :
    fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ (c * A) ∈
        wtLE p _ (ModP.Fbar p) (fn96 n k τ) (mulPow n k) ∧
      powSubOne p (ModP.Fbar p) n k hn τ (mulPow n k)
          (fn173 (s := s) p (ModP.Fbar p) n k τ (c * A)) ∈
        Arithmetic2.relSpan p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ u) *
          wtLE p _ (ModP.Fbar p) 1 (2 * (mulPow n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => mulDef_le_add_one_mul_pow (m + 1) k τ l (hτ l).2
  have h11 : A ∈ wtLE p _ _ (fun l => (mulDefSupEq (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := mem_wtLE_dep_iff.2 fun a ha =>
    (wdeg_le_wdeg2 (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [wdeg_eq_gt_eq_mul_wdeg_one]
      exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, h14⟩ := eq_mem_wtLE_add (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := h11)
  have fac := elim_eq_gt_map (r := aevalGenPtEqGtFbar (s := s) p (m + 1) k τ ρ u)
    (b := fun i => sumMemRange8 p _ (m + 1) (supEqGtWeightDef (mulDefSupEq (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (supEq_le_mul _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => sumMem_eq_coeff_mem _ (m + 1) k τ _ hj)
    (fun i j hj => aevalGen_eq_inl_coeff (m + 1) k τ ρ u i hj)
  have le_mul_pow_mul_and : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      mulPow (m + 1) k := by
    have powerOf : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := powerOf 4 (by norm_num)
    have h3 := powerOf 3 (by norm_num)
    have h4 := powerOf 1 (by norm_num)
    rw [mulPow, mulAddOneMulPow]
    nlinarith
  have le24 : k ≤ mulPowDef k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [mulPowDef]
    omega
  have h15 := fun i j (hj : j < m + 1) =>
    map_eq_fbar_toRingHom (s := s) (φ := φ) (p := p) k τ ρ i hj
  have h16 := fun i j (hj : j < m + 1) =>
    aevalOne_fbar_aevalGen_eq (s := s) (p := p) k τ ρ hn u i hj
  generalize fn173 (s := s) (φ := φ) p (ModP.Fbar p) (m + 1) k τ = Φ at dA h14 h15 ⊢
  generalize hz : (Sum.elim (fun i => sumMemRange8 (ι := ι) (φ := φ) (s := s) p
    (ModP.Fbar p) (m + 1) (supEqGtWeightDef (mulDefSupEq (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (aevalOne (ModP.Fbar p) (m + 1) m.succ_pos).toRingHom
        (aevalGenPtEqGtFbar (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (ModP.Fbar p) (fun _ : κ => m + 1) (aevalGenPtEq p (m + 1) ρ)) =
      (ev (ModP.Fbar p) _ z).comp (ev _ _ (genPtInlMul p (ModP.Fbar p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, eq_map_ringHom, eq_map_ringHom]
    refine DFunLike.congr_fun (eq152 fun i => ?_) Q
    have t := fun y => truncate_dep_map_dep (K := ModP.Fbar p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => h15 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (absInrInl3 p (ModP.Fbar p) (m + 1)) (sumMem (s := s)
          (mulDefSupEq (m + 1) k τ) (supEqGtWeightDef (mulDefSupEq (m + 1) k τ) (ρ i)) (ρ i))) :=
      NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => by rw [← hz]; exact h16 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [WittPt.map, genPtInlMul] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, eqGt5⟩ : ∃ Z : Submodule (ModP.Fbar p) (Alg (ModP.Fbar p)
      fun _ : UnitFinAbbrev ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ wtLE p _ _ (fn96 (m + 1) k τ) (mulPow (m + 1) k) ∧
        powSubOne p _ (m + 1) k hn τ (mulPow (m + 1) k) (X * Φ A) ∈
          Arithmetic2.relSpan p _ (m + 1) (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p (m + 1) k τ ρ u) *
            wtLE p _ _ 1 (2 * (mulPow (m + 1) k : ℝ)) :=
    ⟨(wtLE p _ _ (fn96 (m + 1) k τ) (mulPow (m + 1) k) ⊓
      (Arithmetic2.relSpan p _ (m + 1) (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p (m + 1) k τ ρ u) *
        wtLE p _ _ 1 (2 * (mulPow (m + 1) k : ℝ))).comap
      ({ toFun := powSubOne p _ (m + 1) k hn τ (mulPow (m + 1) k)
         map_add' := sumMem_add_eq_sumMem_add_sumMem _
         map_smul' := sumMem_smul_eq_smul _ } : _ →ₗ[ModP.Fbar p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← eqGt5, ← AlgHom.comp_apply, e]
  refine mem14 _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine mem14 _ fun b hb => ?_
  have lo : wdeg p (elimEqGt10 κ) b = wdeg p 1 a :=
    (isWeightedHomogeneous_varT_eq_gt_add_one_eq _ a (mem_support_iff.1 hb)).trans
      (by simp [elimEqGt10, wdeg_eq_gt_eq_mul_wdeg_one])
  have hi : wdeg p 1 b = 2 * wdeg p 1 a :=
    (isWeightedHomogeneous_varT_eq_gt_add_one_eq 1 a (mem_support_iff.1 hb)).trans
      (by rw [← wdeg_eq_gt_eq_mul_wdeg_one]; norm_num)
  have x2 := mem_wtGE_dep_iff.1 hB.1 a ha
  have hak := mem_wtLE_dep_iff.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, h6, h8, h9, h10⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine h8.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have h17 : (m : ℝ) * wdeg p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have h18 := (Nat.cast_le (α := ℝ)).2 le_mul_pow_mul_and
  have h19 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have h20 : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 h18 dA h14
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * mulPow (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ mulPow (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have zeroDefGe : (N' : ℝ) / (p : ℝ) ^ m = mulPow (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have powMulField := aevalOne_add_one_succ_pos e2
  have mul_le_add5 : β * Φ A ∈ wtLE p _ _ (fn96 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    wtLE2 (by linarith) (mul_mem_wtLE_dep_add h9 dA)
  rw [eqGt5, e1, mul_assoc]
  refine ⟨wtLE2 (by linarith) (mul_mem_wtLE_dep_add (mem_abs_add_one.1 powMulField) mul_le_add5), ?_⟩
  rw [powSubOne, Nat.add_sub_cancel, hN', sumMem_add_mul_eq powMulField (mem_abs_add_one.2 mul_le_add5),
    sumMem_aevalOne_eq e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_wtGE_dep_iff.2 fun x hx => ?_, mem_wtLE_dep_iff.2 fun x hx => ?_⟩,
    rfl⟩ (wtLE2 ?_ (sumMem_mem_wtLE_one (mul_mem_wtLE_dep_add h10 h14)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), h6, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), h6, lo]
    exact hak.trans (by exact_mod_cast le24)
  · rw [Nat.add_sub_cancel]
    linarith

end ExplicitBounds2.NSMulDefLe
