import Arithmetic.ExplicitBounds.NSAlgAlgEq.LtCoeffIffTruncateEq

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section eq8
variable (S : Type) [CommRing S]

private def eq8 : NSAux32.RFiltration S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem mem_iff_zero_le {x : ℤ} {a : S} : a ∈ (eq8 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem monotone22 : Monotone (eq8 S).F := fun _ _ h _ ha =>
  mem_iff_zero_le.2 ((mem_iff_zero_le.1 ha).imp_left h.trans')

private theorem leCoeff_zero {p m : ℕ} (a : WittVector p S) : NSAux32.LeCoeffMemMulPow (eq8 S) 0 m a :=
  fun _ _ => mem_iff_zero_le.2 (Or.inl (by simp))

end eq8

section Sec159
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : NSAux32.RFiltration R} {m : ℕ}

private theorem leCoeff_prod_pow (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, NSAux32.LeCoeffMemMulPow F (γ v) m (z v)) (d : σ →₀ ℕ) :
    NSAux32.LeCoeffMemMulPow F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (NSAux32.LeCoeffMemMulPow.one_one : NSAux32.LeCoeffMemMulPow F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem leCoeff_add_mul_pow {z z' : WittVector p R} {γ δ : ℤ} (hz : NSAux32.LeCoeffMemMulPow F γ m z)
    (hz' : NSAux32.LeCoeffMemMulPow F γ m z') (hd : NSAux32.LeCoeffMemMulPow F (δ + γ) m (z - z')) (k : ℕ) :
    NSAux32.LeCoeffMemMulPow F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (NSAux32.LeCoeffMemMulPow.trivObj : NSAux32.LeCoeffMemMulPow F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((NSAux32.LeCoeffMemMulPow.aux16 (γ := k * γ) fun i hi => ?_).mul hd).aux409 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).aux409 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem leCoeff_add_weight_prod (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, NSAux32.LeCoeffMemMulPow F (γ v) m (z v)) (hz' : ∀ v, NSAux32.LeCoeffMemMulPow F (γ v) m (z' v))
    (hd : ∀ v, NSAux32.LeCoeffMemMulPow F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    NSAux32.LeCoeffMemMulPow F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (NSAux32.LeCoeffMemMulPow.trivObj : NSAux32.LeCoeffMemMulPow F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).aux409 (by ring)).add
      (((leCoeff_add_mul_pow (hz v) (hz' v) (hd v) k).mul (leCoeff_prod_pow z' γ hz' b)).aux409 (by ring))

end Sec159

section weights

private theorem wdeg_one_mul_pow {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : Mon fun _ : κ => m + 1) :
    wdeg p 1 J * (p : ℝ) ^ m = Finsupp.weight (pow4 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← wdeg_one_mul_pow_eq_mul (m + 1) J]
  ring

private theorem weight_elim_eq_gt {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem one_le_sum {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev fn104 {ι : Type} {dep : ι → ℕ} (Φ : NSAux32.RFiltration S) (k : ℤ) :
    NSAux32.RFiltration (Alg S dep) :=
  eqEq2 Φ (k • Finsupp.weight (pow4 p))

private theorem leCoeff_map_ringHom {σ : Type} {Φ : NSAux32.RFiltration S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : NSAux32.LeCoeffMemMulPow Φ γ m a) :
    NSAux32.LeCoeffMemMulPow (eqEq2 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact mem_eqEq2 w (ha j hj)

private theorem leCoeff4 {ι : Type} {dep : ι → ℕ} (Φ : NSAux32.RFiltration S) (k : ℤ) (m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (fn104 p Φ k) (-k) m (genPt p dep S l) :=
  leCoeff6 _ l m fun v _ => mem_eqEq v (by simp [Finsupp.weight_single, pow4])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem leCoeff_mul_sub_eval₂ {Φ : NSAux32.RFiltration S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, NSAux32.LeCoeffMemMulPow Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : WittPt p ν (Alg S fun _ : κ => m + 1)}
    (hc : ∀ i, NSAux32.LeCoeffMemMulPow (fn104 p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-1) m (η i)) (i : ν) :
    NSAux32.LeCoeffMemMulPow (fn104 p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (genPt p _ S)) (N i)) ∧
      NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (genPt p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [one_le_sum (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine NSAux32.LeCoeffMemMulPow.aux16 fun d hd => ?_
  · have hz (v : ν ⊕ κ) : NSAux32.LeCoeffMemMulPow (fn104 p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (genPt p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact leCoeff4 Φ _ m l
    refine ((leCoeff_map_ringHom _ (hN i d)).mul (leCoeff_prod_pow _ _ hz d)).mono (monotone_eqEq2 hΦ _) ?_
    rw [weight_elim_eq_gt]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (genPt p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact leCoeff4 (eq8 S) 1 m l
    refine ((leCoeff_map_ringHom _ (leCoeff_zero ((N i).coeff d))).mul (leCoeff_prod_pow _ _ hz d)).mono
      (monotone_eqEq2 monotone22 _) ?_
    rw [weight_elim_eq_gt]
    linarith [(key d hd).2]

private theorem leCoeff_one_sub_eval₂
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : WittPt p ν (Alg S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-1) m (η i))
    (h6 : ∀ i, NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-1) m (η' i))
    (hd : ∀ i, NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (genPt p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (genPt p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine NSAux32.LeCoeffMemMulPow.aux16 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (genPt p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (genPt p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v fn94 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp fn94)
      · rfl
    rw [he, sub_self, mul_zero]
    exact NSAux32.LeCoeffMemMulPow.trivObj
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : WittPt p ν (Alg S fun _ : κ => m + 1))
      (hζ : ∀ i, NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (genPt p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact leCoeff4 (eq8 S) 1 m l
  have x2 (v : ν ⊕ κ) : NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (genPt p _ S) v - Sum.elim η' (genPt p _ S) v) := by
    rcases v with l | l
    · exact (hd l).aux409 (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact NSAux32.LeCoeffMemMulPow.trivObj
  refine ((leCoeff_map_ringHom _ (leCoeff_zero ((N i).coeff d))).mul (leCoeff_add_weight_prod _ _
      _ _ (hz η hη) (hz η' h6) x2 d)).mono (monotone_eqEq2 monotone22 _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := one_le_sum (f := fun l => d (.inl l)) hl
  rw [weight_elim_eq_gt]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [one_le_sum (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem factPrime40 : FactPrimeCommRingFintypeDecidableEq := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, x2, hη⟩ : ∃ η : ℕ → WittPt p ν (Alg S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (genPt p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (genPt p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      NSAux32.LeCoeffMemMulPow (fn104 p Φ (2 * c)) (-c) m (η r i) ∧
        NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [x2] using ⟨NSAux32.LeCoeffMemMulPow.trivObj, NSAux32.LeCoeffMemMulPow.trivObj⟩
    | succ r ih =>
      rw [hη]
      exact leCoeff_mul_sub_eval₂ hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      NSAux32.LeCoeffMemMulPow (fn104 p (eq8 S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [x2] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (leCoeff_one_sub_eval₂ hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).aux409
        (by push_cast; ring)
  have h6 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [wtGE, mem_restrictSupport_iff]
    intro J tendstoAtTop
    rcases mem_iff_zero_le.1 (mem_eqEq_iff_coeff.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ h6, wdeg_one_mul_pow]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (pow4 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp tendstoAtTop)
  · refine hΦ ?_ (mem_eqEq_iff_coeff.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, weight_pow_eq_sum]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (genPt p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, wtGE, mem_restrictSupport_iff]
    intro J tendstoAtTop
    rcases mem_iff_zero_le.1 (mem_eqEq_iff_coeff.1 ((diff (t * p ^ m) i).sub6 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right h6, wdeg_one_mul_pow]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (pow4 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp tendstoAtTop)

end ExplicitBounds2.NSAlgAlgEq
