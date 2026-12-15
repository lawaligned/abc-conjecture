import Arithmetic.ExplicitBounds.NSAlgAlgEq.IsUnitFieldAnd
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.WdegOneBotBotEq
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section pow4

def pow4 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : VarT dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem zero_le_weight_pow {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    0 ≤ Finsupp.weight (pow4 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [pow4, nsmul_eq_mul]; positivity

theorem one_le_weight_pow {ι : Type} {dep : ι → ℕ} {a : Mon dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (pow4 p) a := by
  obtain ⟨v, fn94⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) fn94)
  · simp only [pow4, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 fn94)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [pow4, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem weight_pow_eq_sum {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : Mon dep) : Finsupp.weight (pow4 p) J = ∑ l, (pdeg p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [pdeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [pdeg, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [pdeg, pow4, Finsupp.weight_single]
    · intro l _ hl
      simp [pdeg, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem wdeg_one_mul_pow_eq_mul {ι : Type} (n : ℕ) (a : Mon fun _ : ι => n) :
    wdeg p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (pow4 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [wdeg, pow4, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, varWt]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem wdeg_one_le_iff_pow_le {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mon fun _ : ι => n) (k : ℝ) :
    wdeg p 1 a ≤ k ↔ (Finsupp.weight (pow4 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (pow4 p) a : ℝ) = wdeg p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← wdeg_one_mul_pow_eq_mul, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem mem_wtLE_one {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : NSEq.AlgEqGt K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (NSAux32.eqCarrierEqAbsMem K (pow4 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ wtLE p _ K 1 c := by
  refine mem_wtLE_dep_iff.2 fun a ha => (wdeg_one_le_iff_pow_le hn a c).2 ?_
  exact_mod_cast (NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hf a ha).trans hx

end pow4

section eqEq2
variable {σ S : Type} [CommRing S]

def eqEq2 (Φ : NSAux32.RFiltration S) (w : (σ →₀ ℕ) →+ ℤ) : NSAux32.RFiltration (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mem_eqEq_iff_coeff {Φ : NSAux32.RFiltration S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (eqEq2 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem monotone_eqEq2 {Φ : NSAux32.RFiltration S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (eqEq2 Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((mem_eqEq_iff_coeff.1 hP) J)

theorem mem_eqEq2 {Φ : NSAux32.RFiltration S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (eqEq2 Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem mem_eqEq {Φ : NSAux32.RFiltration S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (eqEq2 Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end eqEq2

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem ltCoeff_iff_truncate_eq {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    NSEq.LtCoeffEq n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem map_ringHom_eq {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittPt p ι S) (Q : Alg K dep) :
    ev K dep (WittPt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (eq_map_ringHom (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem genPt_monomial_one_eq_monomial_one {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : Mon dep) : ev K dep (genPt p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := genPt_eq (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem map_ringHom_alg_add_genPt {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : WittPt p ι B) (R : Alg K dep) (I : Mon dep) :
    (ev K dep (WittPt.map (C : B →+* Alg B dep) x + genPt p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [mul_mul (WittPt.map C x) (genPt p dep B) R (s := insert I (field42 p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [map_ringHom_eq, genPt_monomial_one_eq_monomial_one, coeff_C_mul]
  · intro J _ tendstoAtTop
    simp [map_ringHom_eq, genPt_monomial_one_eq_monomial_one, coeff_C_mul, coeff_monomial, tendstoAtTop]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem leCoeff6 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : NSAux32.RFiltration (Alg R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : VarT dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    NSAux32.LeCoeffMemMulPow Φ γ m (genPt p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [genPt, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [genPt, hj]

omit [Fact p.Prime] in
theorem monomial_mem_mul {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : NSAux32.RFiltration S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittPt p ι S} {γ : ℤ}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow Φ γ (n - 1) (z l)) (a : Mon fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (pow4 p) a) := by
  refine Φ.aeval_mem3 hm hK (fun v => γ * pow4 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end ExplicitBounds2.NSAlgAlgEq
