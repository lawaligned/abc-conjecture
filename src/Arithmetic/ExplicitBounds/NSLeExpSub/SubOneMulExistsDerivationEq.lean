import Arithmetic.ExplicitBounds.NSLeExpSub.SubOneSubLtOutPrime

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [Struct69 k F] [Fact p.Prime] in
private theorem pow_eq_zero2 (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [Struct69 k F] [Algebra k F] in
private theorem pow_eq4 (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem existsDerivation_pow_mul_pow (hx : TranscendentalAndIsSeparable k x) (c : F) (n : ℕ) :
    existsDerivationEq k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, pow_eq_zero2 p (existsDerivationEq k x) c, Derivation.leibniz_pow,
    existsDerivation_eq_one hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem subOne_eq_sub_one (hx : TranscendentalAndIsSeparable k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    subOneSub_lt p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := eq_sum_fin_pow p hx h
  unfold subOneSub_lt existsFinImp
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem subOne_zero_eq_zero (hx : TranscendentalAndIsSeparable k x) : subOneSub_lt p x 0 = 0 := by
  have h := subOne_add_eq_subOne_add_subOne p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem subOne_sum_mem_eq (hx : TranscendentalAndIsSeparable k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    subOneSub_lt p x (∑ i ∈ s, f i) = ∑ i ∈ s, subOneSub_lt p x (f i) :=
  map_sum (AddMonoidHom.mk' (subOneSub_lt p x) (subOne_add_eq_subOne_add_subOne p hx)) f s

private theorem subOne_mul_eq_mul_subOne (hx : TranscendentalAndIsSeparable k x) (n : ℕ) (h : F) :
    subOneSub_lt p x (n * h) = n * subOneSub_lt p x h := by
  conv_lhs => rw [← pow_eq4 p n]
  exact subOne_pow_mul_eq p hx _ h

private theorem subOne_pow_eq_zero (hx : TranscendentalAndIsSeparable k x) {m : ℕ} (hm : m < p - 1) :
    subOneSub_lt p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [subOne_eq_sub_one p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem subOne_existsDerivation_eq_zero (hx : TranscendentalAndIsSeparable k x) (u : F) : subOneSub_lt p x (existsDerivationEq k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := eq_sum_fin_pow p hx u
  rw [hc, map_sum, subOne_sum_mem_eq p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [existsDerivation_pow_mul_pow p hx, subOne_pow_mul_eq p hx, subOne_mul_eq_mul_subOne p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [subOne_pow_eq_zero p hx (by omega), mul_zero, mul_zero]

private theorem subOne_pow_mul_existsDerivation (hx : TranscendentalAndIsSeparable k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    subOneSub_lt p x (u ^ i * existsDerivationEq k x u) = 0 := by
  have h6 : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * existsDerivationEq k x u) = existsDerivationEq k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (subOneSub_lt p x) key
  rw [subOne_mul_eq_mul_subOne p hx, subOne_existsDerivation_eq_zero p hx] at this
  exact (mul_eq_zero.mp this).resolve_left h6

variable (k) in
private def subOnePowSub (x f : F) : F := subOneSub_lt p x (f ^ (p - 1) * existsDerivationEq k x f)

private theorem subOne_mul_eq_mul (hx : TranscendentalAndIsSeparable k x) (f g : F) :
    subOnePowSub k p x (f * g) = f * subOnePowSub k p x g + g * subOnePowSub k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * existsDerivationEq k x (f * g) =
      f ^ p * (g ^ (p - 1) * existsDerivationEq k x g) + g ^ p * (f ^ (p - 1) * existsDerivationEq k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [subOnePowSub]
  rw [e, subOne_add_eq_subOne_add_subOne p hx, subOne_pow_mul_eq p hx, subOne_pow_mul_eq p hx]

private theorem subOne_one_add_eq (hx : TranscendentalAndIsSeparable k x) (u : F) :
    subOnePowSub k p x (1 + u) = subOnePowSub k p x u := by
  simp only [subOnePowSub]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    subOne_sum_mem_eq p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb h6
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * existsDerivationEq k x u =
        ((p - 1).choose b : F) * (u ^ b * existsDerivationEq k x u) := by ring
    rw [e, subOne_mul_eq_mul_subOne p hx, subOne_pow_mul_existsDerivation p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem subOne_add_eq_subOne (hx : TranscendentalAndIsSeparable k x) (f g : F) :
    subOnePowSub k p x (f + g) = subOnePowSub k p x f + subOnePowSub k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [subOnePowSub, subOne_zero_eq_zero p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, subOne_mul_eq_mul p hx, subOne_one_add_eq            p hx]
    conv_rhs => rw [e2, subOne_mul_eq_mul p hx]
    ring

private def mk'EqMap_add' (hx : TranscendentalAndIsSeparable k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := subOnePowSub k p x
      map_add' := subOne_add_eq_subOne p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [subOne_mul_eq_mul p hx]
        simp [subOnePowSub, Derivation.map_algebraMap, subOne_zero_eq_zero p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact subOne_mul_eq_mul p hx f g

private theorem subOne_pow_sub_one_mul_existsDerivation_eq (hx : TranscendentalAndIsSeparable k x) (t : F) :
    subOneSub_lt p x (t ^ (p - 1) * existsDerivationEq k x t) = existsDerivationEq k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (eq_smul_existsDerivation hx (mk'EqMap_add' p hx))
  have h1 : mk'EqMap_add' p hx x = 1 := by
    change subOneSub_lt p x (x ^ (p - 1) * existsDerivationEq k x x) = 1
    rw [existsDerivation_eq_one hx, mul_one, subOne_pow_sub_one p hx]
  simp only [h1, one_smul] at h
  exact h

theorem subOne_mul_existsDerivation_eq {t : F} (hx : TranscendentalAndIsSeparable k x) (ht : TranscendentalAndIsSeparable k t) (h : F) :
    subOneSub_lt p x (h * existsDerivationEq k x t) = subOneSub_lt p t h * existsDerivationEq k x t := by
  obtain ⟨c, hc, -⟩ := eq_sum_fin_pow p ht h
  rw [subOne_eq_sub_one p ht c hc, hc, Finset.sum_mul, subOne_sum_mem_eq p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, subOne_pow_mul_eq p hx, subOne_pow_sub_one_mul_existsDerivation_eq p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, subOne_pow_mul_eq p hx, subOne_pow_mul_existsDerivation p hx t hi', mul_zero]
  · simp

theorem subOne_eq_zero_iff (hx : TranscendentalAndIsSeparable k x) (h : F) :
    subOneSub_lt p x h = 0 ↔ ∃ u : F, h = existsDerivationEq k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ subOne_existsDerivation_eq_zero p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := eq_sum_fin_pow p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← subOne_eq_sub_one p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [existsDerivation_pow_mul_pow p hx, Nat.add_sub_cancel, mul_pow, inv_pow, pow_eq4 p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have h6 : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end ExplicitBounds2.NSLeExpSub
