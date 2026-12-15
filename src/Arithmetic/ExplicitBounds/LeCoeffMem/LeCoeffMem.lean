import Support.NSAux.NSAddOnePow.VerschiebungEqPow

noncomputable section

namespace ExplicitBounds2

open NSAux32

def LeCoeffMem (p : ℕ) {S : Type} [CommRing S] (Φ : RFiltration S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : RFiltration S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
private theorem LeCoeffMem.leCoeff_add_mul (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    LeCoeffMemMulPow Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem LeCoeffMem.mono (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a) (h : γ ≤ δ) :
    LeCoeffMem p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem LeCoeffMem.trivObj : LeCoeffMem p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem LeCoeffMem.add (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a) (hb : LeCoeffMem p Φ α γ m b) :
    LeCoeffMem p Φ α γ m (a + b) :=
  fun j hj => (LeCoeffMemMulPow.add (ha.leCoeff_add_mul hΦ hj) (hb.leCoeff_add_mul hΦ hj)) j le_rfl

private theorem LeCoeffMem.sub6 (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a) :
    LeCoeffMem p Φ α γ m (-a) :=
  fun j hj => (LeCoeffMemMulPow.sub6 (ha.leCoeff_add_mul hΦ hj)) j le_rfl

theorem LeCoeffMem.aux16 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, LeCoeffMem p Φ α γ m (c i)) : LeCoeffMem p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact LeCoeffMem.trivObj
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem LeCoeffMem.leCoeff2 (hΦ : Monotone Φ.F) (ha : LeCoeffMemMulPow Φ γ m a) : LeCoeffMem p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)) (ha j hj)

omit [Fact p.Prime] in
theorem LeCoeffMem.leCoeff_sub (hΦ : Monotone Φ.F) (ha : LeCoeffMemMulPow Φ γ m a) (h0 : a.coeff 0 = 0) :
    LeCoeffMem p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]

private theorem LeCoeffMem.leCoeff_verschiebungEq2 {i : ℕ} {x : S}
    (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) : LeCoeffMem p Φ α γ m (NSAddOnePow.verschiebungEqPow p i x) := by
  intro j _
  rw [NSAddOnePow.verschiebungEq_coeff_eq_zero]
  split_ifs with h
  · exact h ▸ hx
  · exact zero_mem _

private theorem LeCoeffMem.congr (ha : LeCoeffMem p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : LeCoeffMem p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  exact this ▸ ha j hj

theorem LeCoeffMem.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a)
    (hb : LeCoeffMem p Φ α δ m b) : LeCoeffMem p Φ α (γ + δ) m (a * b) := by
  refine LeCoeffMem.congr (a := (∑ i ∈ Finset.range (m + 1), NSAddOnePow.verschiebungEqPow p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), NSAddOnePow.verschiebungEqPow p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine LeCoeffMem.aux16 hΦ fun i hi => LeCoeffMem.aux16 hΦ fun l hl => ?_
    rw [NSAddOnePow.verschiebungEq_mul_verschiebungEq_eq]
    apply LeCoeffMem.leCoeff_verschiebungEq2
    have h1 := Φ.pow (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (p ^ l)
    have h2 := Φ.pow (hb l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← NSAddOnePow.truncate_add_one_eq, ← NSAddOnePow.truncate_add_one_eq]

private theorem add_coeff_sub_coeff_sub_coeff_eq (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selMat : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set mulPow2 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ x : WittVector p S, ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    simp [selMat, P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + mulPow2)) := by
    have fieldMulEqProdFinPow : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have mulSubEq : WittVector.select P b + mulPow2 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -fieldMulEqProdFinPow - mulSubEq
  have hab := Eq2.lt_add_coeff_eq (hi a) (hi b)
  have hcab := Eq2.lt_add_coeff_eq (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · simp only [c2, selMat, P, lt_irrefl, not_false_eq_true, ↓reduceIte]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      simp [selMat, P, hl]

omit [Fact p.Prime] in
private theorem LeCoeffMem.leCoeff_sub_add_mul (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a) {j : ℕ}
    (hj : j ≤ m) : LeCoeffMemMulPow Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have selMat : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [selMat]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α)]
  · exact zero_mem _

private theorem LeCoeffMem.add_coeff_sub_coeff_sub_coeff_mem (hΦ : Monotone Φ.F) (ha : LeCoeffMem p Φ α γ m a)
    (hb : LeCoeffMem p Φ α γ m b) {j : ℕ} (hj : j ≤ m) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [add_coeff_sub_coeff_sub_coeff_eq]
  exact (LeCoeffMemMulPow.add (ha.leCoeff_sub_add_mul hΦ hj) (hb.leCoeff_sub_add_mul hΦ hj)) j le_rfl

theorem LeCoeffMem.sum_mem_coeff_sub (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, LeCoeffMem p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, LeCoeffMem p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (LeCoeffMem.add_coeff_sub_coeff_sub_coeff_mem hΦ (h i (Finset.mem_insert_self _ _))
      (LeCoeffMem.aux16 hΦ hmem) hj) (ih hmem)

variable (p) in
def eqCarrierEq4 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : RFiltration (WittVector p S) where
  F γ :=
    { carrier := {a | LeCoeffMem p Φ α γ m a}
      add_mem' := LeCoeffMem.add hΦ
      zero_mem' := LeCoeffMem.trivObj
      neg_mem' := LeCoeffMem.sub6 hΦ }
  one := LeCoeffMem.leCoeff2 hΦ LeCoeffMemMulPow.one_one
  mul := LeCoeffMem.mul hΦ

theorem mem_eqCarrier_iff_leCoeff [CharP S p] (hΦ : Monotone Φ.F) :
    a ∈ (eqCarrierEq4 p hΦ α m).F γ ↔ LeCoeffMem p Φ α γ m a :=
  Iff.rfl

theorem monotone_eqCarrier [CharP S p] (hΦ : Monotone Φ.F) :
    Monotone (eqCarrierEq4 p hΦ α m).F :=
  fun _ _ h _ ha => LeCoeffMem.mono hΦ ha h

end ExplicitBounds2
