import Arithmetic.ExplicitBounds.Zero.ElimEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)

private theorem pred27 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : Pred19 w a P) (hab : a ≤ b) : Pred19 w b P := fun d hd => (h d hd).trans hab

private theorem pred_add_mul {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : Pred19 w a P) (hQ : Pred19 w b Q) : Pred19 w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem pred_mvPolynomial {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    Pred19 w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem pred_zero_mvPolynomial {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    Pred19 w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem pred_mul_pow {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : Pred19 w a P) (k : ℕ) : Pred19 w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using pred_zero_mvPolynomial (R := R) w 1
  | succ k ih => exact pred27 (by rw [pow_succ]; exact pred_add_mul ih h) (by rw [Nat.succ_mul])

private theorem pred_sum_mem_prod {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, Pred19 w (f i) (g i)) :
    Pred19 w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pred_zero_mvPolynomial (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact pred_add_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev addOneDefInlZeroOption (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def inlZeroSucc_pos {ι : Type} (m : ℕ) (o : Option ι) : VarT (addOneDefInlZeroOption ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def absInlEq16 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : NSEq.optionFinAdd n m → VarT
    (addOneDefInlZeroOption ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def powOneFin (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : VarT dep) : ℕ := p ^ v.1.2

private theorem powOne_absInl_eq_elimEq (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    NSEq.optionFinAdd n m) :
    powOneFin p (absInlEq16 e v) = NSEq.elimEqGtPowEq p v := by
  rcases v with v | i
  · rfl
  · simp [powOneFin, absInlEq16, NSEq.elimEqGtPowEq]

private theorem wdeg_one_option_imp {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : Mon (addOneDefInlZeroOption ι m)) :
    wdeg p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (powOneFin p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [wdeg, varWt, powOneFin, addOneDefInlZeroOption, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem eq_one_coeff_one {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : WittPt p κ A) (v : VarT dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [CoreLib.JetTheory.Jet.ev, aeval_X]

private theorem eq_algebraMap {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : WittPt p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [CoreLib.JetTheory.Jet.ev, aeval_C]

private theorem rename_eq_eq_gt_one {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : WittPt p κ A) (g : τ → VarT dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [CoreLib.JetTheory.Jet.ev, aeval_rename]
  rfl

private theorem elim_option_eq_gt {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        NSEq.optionFinAdd n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (absInlEq16 e v).1.1).coeff (absInlEq16 e v).1.2 =
      NSEq.logValue p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [absInlEq16, NSEq.logValue, WittVector.teichmuller_coeff_zero]

private theorem pow_coeff_zero_eq_coeff_zero_pow2 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def toNatMulAdd (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem toNat_le_mul_natAbs {P k : ℕ} (c : ℤ) (hk : k ≤ P) : toNatMulAdd P c k ≤ 2 * P * c.natAbs := by
  rw [toNatMulAdd, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem pow_mul_natAbs_mul {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ toNatMulAdd P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, toNatMulAdd]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def sumMemSupport8 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : Alg K (addOneDefInlZeroOption ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (inlZeroSucc_pos m none) ^ toNatMulAdd P (c i) (a i) *
    X (inlZeroSucc_pos m (some (e.symm i))) ^ a i

private theorem addOne_elim_option_eq {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ restrictSupportAbsLe p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (addOneDefInlZeroOption ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (sumMemSupport8 K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, sumMemSupport8, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, eq_one_coeff_one, eq_algebraMap, aeval_monomial]
  simp only [inlZeroSucc_pos, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (pow_mul_natAbs_mul _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem pred_powOne_mul_pow {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ restrictSupportAbsLe p K n m) :
    Pred19 (powOneFin p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (sumMemSupport8 K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine Pred19.aux16 fun a ha => ?_
  refine pred27 (pred_add_mul (pred_zero_mvPolynomial _ _) (pred_sum_mem_prod (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine pred27 (pred_add_mul (pred_mul_pow (pred_mvPolynomial _ _) _) (pred_mul_pow (pred_mvPolynomial _ _) _)) ?_
  simp only [powOneFin, inlZeroSucc_pos, pow_zero, mul_one]
  exact Nat.add_le_add (toNat_le_mul_natAbs _ (hsupp a ha i)) (hsupp a ha i)

private def inlZeroNonePow (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (p3 : MvPolynomial (NSEq.optionFinAdd n m) (MvPolynomial (Fin n) K)) :
    Alg K (addOneDefInlZeroOption ι m) :=
  X (inlZeroSucc_pos m none) ^ N₀ * ∑ b ∈ p3.support, sumMemSupport8 K m P e c (p3.coeff b) *
    ∏ v ∈ b.support, X (absInlEq16 e v) ^ b v

private theorem addOne_elim_option_eq_gt_elim_eq {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (p3 : MvPolynomial (NSEq.optionFinAdd n m) (MvPolynomial (Fin n) K))
    (h6 : ∀ b, p3.coeff b ∈ restrictSupportAbsLe p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (addOneDefInlZeroOption ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (inlZeroNonePow K m (p ^ m) N₀ e c p3) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (NSEq.logValue p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) p3 := by
  rw [inlZeroNonePow, map_mul, map_pow, eq_one_coeff_one, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, addOne_elim_option_eq m e c _ (h6 b) u u' t x h, map_prod]
  simp only [map_pow, eq_one_coeff_one, elim_option_eq_gt, inlZeroSucc_pos, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem pred_powOne_add_mul {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (p3 : MvPolynomial (NSEq.optionFinAdd n m) (MvPolynomial
        (Fin n) K))
    (h6 : ∀ b, p3.coeff b ∈ restrictSupportAbsLe p K n m) (hW : Pred19 (NSEq.elimEqGtPowEq p) κ p3) :
    Pred19 (powOneFin p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (inlZeroNonePow K m (p ^ m) N₀ e c p3) := by
  refine pred_add_mul (pred27 (pred_mul_pow (pred_mvPolynomial _ _) N₀) (by simp [powOneFin, inlZeroSucc_pos])) ?_
  refine Pred19.aux16 fun b hb => pred_add_mul (pred_powOne_mul_pow m e c _ (h6 b)) ?_
  refine pred27 (pred_sum_mem_prod fun v _ => pred_mul_pow (pred_mvPolynomial _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [powOne_absInl_eq_elimEq, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem prod_mem_support_one {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (NSEq.oneEqPowOne p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [NSEq.oneEqPowOne, Ne.symm hi]) (by simp)]
  simp only [NSEq.oneEqPowOne, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem eq_gt_add_one {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ D * p ^ m) (x : WittPt p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (sumMemSupportRenameEq p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [sumMemSupportRenameEq, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i) b) := by
    rw [prod_mem_support_one, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, eq_one_coeff_one, rename_eq_eq_gt_one]
  simp only [zeroDefZero, oneAddOneDefSumMem, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem existsMem_sumMem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : NSEq.ExistsMvPolynomialCoeff p K (restrictSupportAbsLe p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    ExistsMemWtLE p m K (sumMemSupportRenameEq p K e m D q) D k c ε N := by
  obtain ⟨p3, x2, x3, h6⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨inlZeroNonePow K m (p ^ m) N₀ e (fun i => c (e.symm i)) p3, ?_, ?_⟩
  · have hW := pred_powOne_add_mul N₀ κ e (fun i => c (e.symm i)) p3 x2 x3
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change wdeg p 1 a ≤ _
    rw [wdeg_one_option_imp, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have h8 : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero_eq_coeff_zero_pow2,
        pow_coeff_zero_eq_coeff_zero_pow2] at h0
    have x4 := h6 A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [eq_gt_add_one e m D q hD x _ hx',
      addOne_elim_option_eq_gt_elim_eq N₀ e (fun i => c (e.symm i)) p3 x2 u u' t _ (fun i => h8 (e.symm i)),
      ← x4, hsum, hN]
    ring

theorem factPrime110 : FactPrimeField33 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ x2 x3 hV x4 hqW x5 e' ε N hK
  obtain ⟨eqGt5, hF, x6⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have h8 : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ x3
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine existsMem_sumMem e m D _ q x4 0 0 0 (2 * (W * p ^ m)) 0 0
      (eqGt5 _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have h9 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (x5 _ _)
    rw [hsum] at h9
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at h9
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine existsMem_sumMem e m D _ q x4 e' 0            _ _ _ N₀ h9 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine existsMem_sumMem e m D _ q x4 e' 1 _ _ _ 0 (x6 _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end ExplicitBounds2.NS393.Zero4
