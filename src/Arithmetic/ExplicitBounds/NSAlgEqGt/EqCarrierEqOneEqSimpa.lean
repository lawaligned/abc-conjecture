import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
import Support.NSAux.EqCarrierEqAbsMem

noncomputable section
namespace ExplicitBounds2.NS393.NS23
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

namespace NSAlgEqGt

section Weight
variable (p : ℕ)

def pow4 {ι : Type} {dep : ι → ℕ} (a : Mon dep) : ℤ :=
  Finsupp.weight (fun v : VarT dep => (p : ℤ) ^ v.1.2) a

theorem pow_add_eq_pow {ι : Type} {dep : ι → ℕ} (a b : Mon dep) :
    pow4 p (a + b) = pow4 p a + pow4 p b := map_add _ _ _

theorem pow_zero_mon_eq {ι : Type} {dep : ι → ℕ} : pow4 p (0 : Mon dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem wdeg_one_mul_pow_eq_mul {ι : Type} (n : ℕ) (a : Mon fun _ : ι => n) :
    wdeg p 1 a * (p : ℝ) ^ n = p * (pow4 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [wdeg, pow4, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, varWt]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem wdeg_one_le_iff_pow_le {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mon fun _ : ι => n) (k : ℝ) :
    wdeg p 1 a ≤ k ↔ (pow4 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := wdeg_one_mul_pow_eq_mul p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (pow4 p a : ℝ) = wdeg p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem alg_mem_wtLE_one {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : Alg K dep) ∈ wtLE p dep K 1 0 := by
  classical
  rw [mem_wtLE_dep_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def carrierEqAbs5 (x : ℤ) : AddSubgroup (Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ wtLE p _ K 1 (N * wdeg p 1 J) ∧
    (x < pow4 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem alg_eq_gt_eq {h : Alg K fun _ : Φ => n} (hh : h ∈ wtLE p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ carrierEqAbs5 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with tendstoAtTop
  · rw [coeff_C]
    split_ifs with ha
    · subst tendstoAtTop ha
      refine ⟨by simpa [wdeg] using hh, fun h => ?_⟩
      rw [pow_zero_mon_eq] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem map_alg_eq_gt {P : Alg (Alg K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ wtLE p _ K 1 (N * wdeg p 1 J)) :
    (MvPolynomial.map C P : Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ carrierEqAbs5 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [pow_zero_mon_eq]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem alg_eq_gt_eq_gt_eq_gt (v : VarT fun _ : ι => n) :
    (C (X v) : Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ carrierEqAbs5 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with tendstoAtTop
  · subst tendstoAtTop
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [wdeg] using alg_mem_wtLE_one p (1 : K),
        fun h => absurd h (by subst ha; simp [pow4, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def eqCarrierEqOneEqSimpa : NSAux32.RFiltration (Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := carrierEqAbs5 p n N
  one := by simpa using alg_eq_gt_eq (ι := ι) (κ := κ) (N := N) (alg_mem_wtLE_one p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have tendstoAtTop := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_wtLE_dep_add (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← wdeg_add_eq_wdeg_add_wdeg, tendstoAtTop] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, pow_add_eq_pow] at h
      rcases lt_or_ge x (pow4 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem monotone_eqCarrier_eq3 : Monotone (eqCarrierEqOneEqSimpa (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMap_alg_eq_gt (c : K) :
    algebraMap K (Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (eqCarrierEqOneEqSimpa p n N).F 0 := by
  have : algebraMap K (Alg (Alg (Alg K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact alg_eq_gt_eq (alg_mem_wtLE_one p c) le_rfl

theorem pow_mem_zero {S : Type} [CommRing S] (Ψ : NSAux32.RFiltration S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end NSAlgEqGt
end ExplicitBounds2.NS393.NS23
