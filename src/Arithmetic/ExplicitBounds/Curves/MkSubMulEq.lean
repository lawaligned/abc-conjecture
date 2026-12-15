import Arithmetic.ExplicitBounds.Curves.CoeffNeZero

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem sumEq_coeff_eq_derivative_coeff (u : K[X][X]) (n : ℕ) :
    (sumEqGtMonomialDerivative u).coeff n = derivative (u.coeff n) := by
  rw [sumEqGtMonomialDerivative, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem sumEq_mul_eq_sumEq_mul_add_mul (u v : K[X][X]) : sumEqGtMonomialDerivative (u * v) = sumEqGtMonomialDerivative u * v + u * sumEqGtMonomialDerivative v := by
  ext1 n
  simp only [sumEq_coeff_eq_derivative_coeff, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private theorem sumEq_eq_derivative (f : K[X]) : sumEqGtMonomialDerivative (C f) = C (derivative f) := by
  ext1 n
  rw [sumEq_coeff_eq_derivative_coeff, coeff_C, coeff_C]
  split_ifs <;> simp

private def mk'SubMulEq (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (sub_mul_mul_sub G) fun u v => by
    have : sumEqGtMonomialDerivative (u + v) = sumEqGtMonomialDerivative u + sumEqGtMonomialDerivative v := by
      ext1 n; simp only [sumEq_coeff_eq_derivative_coeff, coeff_add, derivative_add]
    simp only [sub_mul_mul_sub, this, derivative_add]
    ring

private theorem subMul_mul_eq_subMul_mul_add_mul (G u v : K[X][X]) :
    sub_mul_mul_sub G (u * v) = sub_mul_mul_sub G u * v + u * sub_mul_mul_sub G v := by
  simp only [sub_mul_mul_sub, sumEq_mul_eq_sumEq_mul_add_mul, derivative_mul]
  ring

private theorem subMul_eq_zero (G : K[X][X]) : sub_mul_mul_sub G G = 0 := by
  rw [sub_mul_mul_sub]
  ring

private theorem subMul_eq_derivative_mul (G : K[X][X]) (f : K[X]) :
    sub_mul_mul_sub G (C f) = derivative G * C (derivative f) := by
  simp only [sub_mul_mul_sub, sumEq_eq_derivative, derivative_C, mul_zero, sub_zero]

private theorem subMul_pow_add_one (G u : K[X][X]) (k : ℕ) :
    sub_mul_mul_sub G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * sub_mul_mul_sub G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, subMul_mul_eq_subMul_mul_add_mul, ih]; push_cast; ring

private theorem subMul_pow_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) :
    sub_mul_mul_sub G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, subMul_pow_add_one, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem dvd_subMul {G w : K[X][X]} (h : G ∣ w) :
    G ∣ sub_mul_mul_sub G w := by
  obtain ⟨v, rfl⟩ := h
  rw [subMul_mul_eq_subMul_mul_add_mul, subMul_eq_zero, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem subMul_mul_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    sub_mul_mul_sub G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [subMul_mul_eq_subMul_mul_add_mul, subMul_eq_derivative_mul, pow_mul', subMul_pow_eq_zero p]
  ring

end Derivation

private theorem derivative_ne_pow_sub {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {m : K[X]} (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (coeff · (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact ⟨m.natDegree + 1, by zify [hp1]; ring⟩
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem exists_ne_zero_and {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (h8 : G.Monic) (h9 : G.natDegree = N)
    (hirr : Irreducible G) (hN : 0 < N) (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let f3 : F[X] := G.map φ
  have m2 : f3.Monic := h8.map φ
  have h10 : Irreducible f3 := (h8.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible f3) := ⟨h10⟩
  let L := AdjoinRoot f3
  let ι : K[X][X] →+* L := (AdjoinRoot.mk f3).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk f3 (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ h8
  have h11 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk f3 ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root f3
  have hsep : f3.Separable := (separable_iff_derivative_ne_zero h10).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have h14 : minpoly F s = f3 :=
    (minpoly.eq_of_irreducible_of_monic h10 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      m2).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, h14]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top f3
  let pb := AdjoinRoot.powerBasis m2.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, h8.natDegree_map, h9]
  have h15 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    h15 ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h16 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h17 : ι X = s := by
      change AdjoinRoot.mk f3 ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, h11, h17, Algebra.smul_def, pow_mul]
  have h6 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [h16]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := h6 (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, h11, hf, sub_self])⟩
  · rw [← hι, h16] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have h18 : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := h6 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, h11, ← hf, mul_left_comm, mul_inv_cancel₀ h18, mul_one, sub_self]

theorem not_dvd_mul_subMul {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : One_leOneLe p a N G b c Δ) (hp : 12 * a * N ^ 2
      < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * sub_mul_mul_sub G R - R * sub_mul_mul_sub G R' - derivative G * powSubOneStructureOneLe p
      * R' ^ 2 := by
  intro x2
  have hpp : p.Prime := Fact.out
  have h8 : 0 < N := by have := hA.two_le; omega
  have h9 : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N h8)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd h8 h1) (by omega)
  have h10 : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have h11 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨h6, hind, hinv⟩ :=
    exists_ne_zero_and p hA.monic hA.natDegree_eq hA.irreducible h8 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : sub_mul_mul_sub G u =
      S ^ p * R' ^ k * (R' * sub_mul_mul_sub G R - R * sub_mul_mul_sub G R') := by
    rw [hu, show p - 1 = k + 1 by omega, subMul_mul_eq_subMul_mul_add_mul, subMul_pow_eq_zero p,
      subMul_mul_eq_subMul_mul_add_mul, subMul_pow_add_one]
    linear_combination (R * R' ^ k * sub_mul_mul_sub G R' * S ^ p) * hcast
  have h14 : G ∣ sub_mul_mul_sub G u - derivative G * powSubOneStructureOneLe p * C n ^ p := by
    have e : sub_mul_mul_sub G u - derivative G * powSubOneStructureOneLe p * C n ^ p =
        S ^ p * R' ^ k * (R' * sub_mul_mul_sub G R - R * sub_mul_mul_sub G R' -
          derivative G * powSubOneStructureOneLe p * R' ^ 2) +
          derivative G * powSubOneStructureOneLe p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right x2 _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := h6 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have h15 : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have h16 : G ∣ C (h ^ p) * sub_mul_mul_sub G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have h17 : sub_mul_mul_sub G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact subMul_pow_eq_zero p G _
    have := dvd_subMul h15
    have hsum := map_sum (mk'SubMulEq G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (mk'SubMulEq G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [mk'SubMulEq, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, subMul_mul_eq_subMul_mul_add_mul, hsum, h17, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => subMul_mul_pow_mul p G (f' i) i] at this
  have h18 : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (sub_mul_mul_sub G u - derivative G * powSubOneStructureOneLe p * C n ^ p) -
          (C (h ^ p) * sub_mul_mul_sub G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [powSubOneStructureOneLe, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h14 _) h16
  have x3 := (h11.dvd_or_dvd h18).resolve_left h10
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ x3) 0 h8
  simp only [e, ↓reduceIte] at h0
  exact derivative_ne_pow_sub p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

end ExplicitBounds2.Curves
