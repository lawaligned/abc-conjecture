module
public import Support.NSAux.NSAlgebraMapRat.SubPowDvdOfExistsRFiltration
public import Support.NSAux.NSAddOnePow.VerschiebungEqPow

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : RFiltration K} {τ : K}

namespace NSEqGtEq3

theorem pow_coeff_zero_eq {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem truncate_add_one_pow_eq_truncate_add {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (fn94 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    truncate_add_one_pow fn94, one_pow, mul_one]

omit [Fact p.Prime] in
theorem eqGt_eq_gt_coeff {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    eqGtEq p (fun j => a.coeff j) = a := by
  ext j
  simp only [eqGtEq, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end NSEqGtEq3

open NSEqGtEq3 in
theorem zero_mem_sub_and (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (eqGt5 : LeCoeffMemMulPow Φ 0 m Z) (h6 : Z.coeff 0 = τ) (hS : ∀ i, LeCoeffMemMulPow Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, LeCoeffMemMulPow Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (oneEqAnd p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (fn282 p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have h8 : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have h9 : Z = t τ * u := by rw [hu, ← mul_assoc, h8, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, h6,
      inv_mul_cancel₀ hΦ.ne]
  have l2 : LeCoeffMemMulPow Φ 1 m u := by
    have := (LeCoeffMemMulPow.leCoeff_teichmuller (p := p) (m := m) hΦ.inv).mul eqGt5
    simpa using this
  have l3 : LeCoeffMemAddMul Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (l2 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have h10 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have h11 : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, truncate_add_one_pow hu0, one_pow]
  have h14 : ∀ r : ℕ, LeCoeffMemMulPow Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (LeCoeffMemAddMul.pow hm l3 ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have h15 : ∀ i, LeCoeffMemMulPow Φ (-1) m (ζ i) := by
    intro i
    have h := ((LeCoeffMemMulPow.pow (LeCoeffMemMulPow.leCoeff_teichmuller (p := p) (m := m) hΦ.inv) (e i)).mul (h14 (e i))).mul (hη i)
    refine LeCoeffMemMulPow.mono hm h ?_
    have := hE i
    push_cast
    omega
  have h16 : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, h8, one_pow, one_mul, map_mul, h11, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have h17 : ∀ i, LeCoeffMemMulPow Φ 0 m (S' i) := fun i => (hS i).add ((h15 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have h18 : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using h15 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with fn94
  have h19 : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [fn94, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (h18 i).1
  have h20 : ∀ i, LeCoeffMemMulPow Φ 0 m (v i) := by
    intro i
    simpa using (LeCoeffMemMulPow.leCoeff_teichmuller (p := p) (m := m) (h18 i).2.2).mul (h17 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with isHomogeneousSubOne2
  have h22 : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (h18 i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [isHomogeneousSubOne2, t]; rw [map_mul, map_pow]
      rw [this]; simp only [fn94, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, h16, h9, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with h24
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have h25 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [h24, ← pow_succ', Nat.sub_add_cancel h25]
    exact this
  set ρ := v i0 ^ e' with hρ
  have h26 : ρ.coeff 0 = 1 := by rw [hρ, pow_coeff_zero_eq, h19, one_pow]
  set u' := u * ρ with hu'
  have h27 : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, h26, one_mul]
  have l4 : LeCoeffMemMulPow Φ 1 m u' := by
    simpa using l2.mul (LeCoeffMemMulPow.pow (h20 i0) e' : LeCoeffMemMulPow Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have h28 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, h19, pow_coeff_zero_eq, h26, one_pow, one_mul]
  have h29 : ∀ i, LeCoeffMemMulPow Φ 0 m (v' i) := by
    intro i
    simpa using (h20 i).mul (LeCoeffMemMulPow.pow (LeCoeffMemMulPow.pow (h20 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, isHomogeneousSubOne2]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (h18 i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, oneEqAnd]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using l4 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using h29 i j hjm
  · intro i
    have h30 : eqGtEq p (fun j => y (i0, j)) = u' := by
      rw [← eqGt_eq_gt_coeff u' h27]; ext j
      rcases j with _ | j
      · simp [eqGtEq, WittVector.coeff_mk]
      · simp [eqGtEq, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [h22 i]
    simp only [fn282, h30, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        truncate_add_one_pow_eq_truncate_add (h19 i) (e' * e i), mul_comm e' (e i), hee, ← truncate_add_one_pow_eq_truncate_add (h19 i), pow_one]
      simp only [T, t, mul_assoc]
    · have h33 : eqGtEq p (fun j => y (i, j)) = v' i := by
        rw [← eqGt_eq_gt_coeff (v' i) (h28 i)]; ext j
        rcases j with _ | j
        · simp [eqGtEq, WittVector.coeff_mk]
        · simp [eqGtEq, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, h33, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, truncate_add_one_pow h26, one_pow, mul_one]

end NSAux32
