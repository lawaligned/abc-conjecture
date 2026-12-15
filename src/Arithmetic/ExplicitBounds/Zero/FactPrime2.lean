import Arithmetic.ExplicitBounds.Zero.AevalEqGtOneMem
import Arithmetic.ExplicitBounds.Zero.ConstantCoeffEqGtAdd

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial CoreLib.JetTheory.Jet Arithmetic2.V.EffectiveForm
open NS393.Zero4.FactPrimeField6

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def oneMemSub (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittPt p ι Ω)
    (v : VarT fun _ : ι => m + 1) : MvPolynomial (VarT fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (oneCoeffOne (m := m) x v)
  else aevalEqGtOneMem T x (eval₂HomMapAlgebraMapGenPtEq (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem eval_oneCoeff_aevalEq_eq (T : Finset ι) (x : WittPt p ι Ω) (q : NSEq.AlgEqGt K
    (m + 1) ι) :
    eval (oneCoeffOne x) (aevalEqGtOneMem T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [aevalEqGtOneMem, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [aevalEqGtOneMem, ev, aeval_X]
    split_ifs <;> simp [oneCoeffOne]

omit [Fact p.Prime] in
private theorem aevalEq_eq_one_mem (T : Finset ι) (x : WittPt p ι Ω) (u : VarT fun _ : ι => m + 1) :
    aevalEqGtOneMem (K := K) T x (X u) = if u.1.1 ∈ T then C (oneCoeffOne x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem pderiv_aevalEq_eq_zero (T : Finset ι) (x : WittPt p ι Ω)
    (q : NSEq.AlgEqGt K (m + 1) ι) {w : VarT fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (aevalEqGtOneMem T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [aevalEqGtOneMem, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, aevalEq_eq_one_mem]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem pderiv_aevalEq_eq_aevalEq (T : Finset ι) (x : WittPt p ι Ω)
    (q : NSEq.AlgEqGt K (m + 1) ι) {w : VarT fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (aevalEqGtOneMem T x q) = aevalEqGtOneMem T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [aevalEqGtOneMem, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, aevalEq_eq_one_mem]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem eval₂HomMapAlgebraMap_coeff_eq2 {S : Type} [CommRing S] [Algebra K S] {y y' : WittPt p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (NSEq.eval₂HomMapAlgebraMap p K y F).coeff j = (NSEq.eval₂HomMapAlgebraMap p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (NSEq.eval₂HomMapAlgebraMap p K y F) =
      WittVector.truncate (j + 1) (NSEq.eval₂HomMapAlgebraMap p K y' F) := by
    simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem pderiv_eval₂HomMapAlgebraMapGenPtEq_eq_zero (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : VarT fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (eval₂HomMapAlgebraMapGenPtEq (m := m) ρ i j) = 0 := by
  classical
  set ψ : NSEq.AlgEqGt K (m + 1) ι →ₐ[K] NSEq.AlgEqGt K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (eval₂HomMapAlgebraMapGenPtEq (m := m) ρ i j) = eval₂HomMapAlgebraMapGenPtEq (m := m) ρ i j := by
    have e1 : ψ (eval₂HomMapAlgebraMapGenPtEq (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (NSEq.eval₂HomMapAlgebraMap p K (genPt p
        (fun _ : ι => m + 1) K) (ρ i)) =
        NSEq.eval₂HomMapAlgebraMap p K
            (fun l => WittVector.map ψ.toRingHom (genPt p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, eval₂HomMapAlgebraMapGenPtEq]
    refine eval₂HomMapAlgebraMap_coeff_eq2 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [genPt, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : VarT (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem varT_eq_gt_add [CharP K p] [Fintype ι] [Fintype (VarT fun _ : ι => m + 1)]
    [DecidableEq (VarT fun _ : ι => m + 1)] (f3 : FactPrimeField9)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : WittPt p ι Ω)
    (h6 : Not_memAevalEq T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : VarT (fun _ : ι => m + 1) =>
      eval (oneCoeffOne x) (pderiv w (oneMemSub T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (VarT fun _ : ι => m + 1) =>
    eval (oneCoeffOne x) (pderiv w (oneMemSub T ρ x v)) with hM
  have c3 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (VarT fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w fn94
    simp [hM, oneMemSub, fn94, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (VarT fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (eval₂HomMapAlgebraMapGenPtEq (m := m) ρ v.1.1 v.1.2)) := by
    intro v w fn94
    simp only [hM, Matrix.of_apply, oneMemSub, ite_eq_right fn94]
    split_ifs with hw
    · rw [pderiv_aevalEq_eq_zero T x _ hw, map_zero]
    · rw [pderiv_aevalEq_eq_aevalEq T x _ hw, eval_oneCoeff_aevalEq_eq]
  let b : (VarT fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have h9 : ∀ v : (VarT fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases fn94 : v.1.1 ∈ T
    · rw [hT v w fn94, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w fn94]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right fn94, ite_eq_right hw] at hvw
          have := h9 v; have := h9 w
          omega
        rw [pderiv_eval₂HomMapAlgebraMapGenPtEq_eq_zero ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let h10 : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have h11 : h10.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := h6.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, h10, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v fn94
    have h1 := h9 v
    have h2 := h9 v₀
    simp only [b] at fn94
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at fn94 ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have fn94 : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (fn94 v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (fn94 v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (h10.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (fn94 v).1, ite_eq_right (fn94 w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (fn94 ⟨_, hvb⟩).2
      obtain rfl : j' = L := (fn94 ⟨_, hwb⟩).2
      exact f3 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show h10.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix h10 from rfl,
      ← RingHom.map_det]
    exact fun h => h11 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem eq_gt_add_one_ne_zero_and [CharP K p] [Fintype ι] (f3 : FactPrimeField9)
    (f4 : FactPrimeFieldAlgebraDecidableEq) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittPt p ι Ω)
    (h8 : ∀ i ∉ T, NSEq.LtCoeffEq (m + 1) (NSEq.eval₂HomMapAlgebraMap p K x (ρ i)) 0)
    (h6 : Not_memAevalEq T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : NSEq.AlgEqGt K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : NSEq.AlgEqGt K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := VarT fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := mul_mem_span_range (oneMemSub (m := m) T ρ x) (oneCoeffOne x)
    (fun v => by
      unfold oneMemSub
      split_ifs with h
      · simp
      · rw [eval_oneCoeff_aevalEq_eq, eval₂HomMapAlgebraMapGenPtEq, eq_gt_add_one_eval₂HomMapAlgebraMap_genPt_eq x (ρ v.1.1) v.2]
        simpa using h8 v.1.1 h v.1.2 v.2)
    (varT_eq_gt_add f3 T ρ x h6)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (oneCoeffOne (m := m) x v) else X v
  have h9 : ∀ q : NSEq.AlgEqGt K (m + 1) ι, σ (aevalEqGtOneMem T x q) =
      aevalEqGtOneMem T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [aevalEqGtOneMem, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aevalEqGtOneMem, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have h10 : ∀ q, eval (oneCoeffOne x) (σ q) = eval (oneCoeffOne x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine f4 p m K Ω ι T x hInj G f (σ s₀) (by rwa [h10]) ?_
  have h1 := hmul (aevalEqGtOneMem T x f) (by rw [eval_oneCoeff_aevalEq_eq, hf])
  have h2 : σ (s₀ * aevalEqGtOneMem T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (oneMemSub (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, h9, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold oneMemSub
  split_ifs with h
  · simp [σ, h]
  · rw [h9]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem factPrime96 : FactPrimeImpFactPrimeImpZero := by
  intro f3 f4 x2 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J h8 h6 hInj x3 t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with x4
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, NSEq.LtCoeffEq (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', NSEq.eval₂HomMapAlgebraMap, MvPolynomial.eval_map] using h8 i hi
  have h2 : Not_memAevalEq T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v fn94 x5 => h6.2 v fn94 fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact h6.1 i hi
    · have := x5 i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, NSEq.eval₂HomMapAlgebraMap] using x3 i hi k
  obtain ⟨x', h9, x6⟩ := x2 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', h9, fun f hf => ?_⟩
  obtain ⟨s, hs, x7⟩ := eq_gt_add_one_ne_zero_and f3 f4 T ρ x h8 h6 hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (carrierEqAbsEq (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change Pred43 p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [eq_gt_add_one_eval₂HomMapAlgebraMap_genPt_eq x' (ρ i) hj]
    have := x6 i hi j (by omega)
    convert this using 2
    simp only [ρ', NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : Pred43 p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle x7
  rw [map_mul] at hmem
  refine Pred43.aux164 ?_ hmem
  rw [constantCoeff_eq_gt_add h9]
  exact hs

end ExplicitBounds2.NS393.Zero4
