import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq
import Arithmetic.ExplicitBounds.TruncateWittVectorEqTruncate
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib Arithmetic2 Arithmetic2.E CoreLib.JetTheory.Jet MvPolynomial

variable {ι φ : Type} {s : ℕ}

section Sec53

variable {p : ℕ} [Fact p.Prime]

private theorem eq_gt_eq_gt3 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : WittPt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : Alg K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem eq_map_toRingHom {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {arg9 : ι' → ℕ}
    (z : WittPt p ι' K) (R : WittPt p ι (Alg K arg9)) (P : Alg K dep) :
    ev K arg9 z (ev K dep R P) = ev K dep (WittPt.map (ev K arg9 z).toRingHom R) P := by
  change (ev K arg9 z).comp (aeval fun v : VarT dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, WittPt.map, WittVector.map_coeff]
  rfl

end Sec53

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def teichmullerInvPow (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittPt p (UnitFinAbbrev ι φ s) K) :
    WittPt p (UnitFinAbbrev ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ absInlEqGtMulDef n k τ v) * x v

private theorem teichmullerInv_coeff_eq_inv (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittPt p (UnitFinAbbrev ι φ s) K)
    (v : UnitFinAbbrev ι φ s) (j : ℕ) :
    (teichmullerInvPow n k τ c x v).coeff j = c⁻¹ ^ (absInlEqGtMulDef n k τ v * p ^ j) * (x v).coeff j := by
  rw [teichmullerInvPow, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, ← pow_mul]

private theorem teichmullerInv_monomial_eq_inv {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : WittPt p (UnitFinAbbrev ι φ s) K) (b : Mon (fun _ : UnitFinAbbrev ι φ s => n)) (r : K) :
    ev K _ (teichmullerInvPow n k τ c x) (monomial b r) =
      c⁻¹ ^ weightVarTEqGtEq p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, teichmullerInv_coeff_eq_inv, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (absInlEqGtMulDef n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ weightVarTEqGtEq p n k τ b := by
    simp only [weightVarTEqGtEq, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem teichmullerInv_sumMem_eq_inv {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : WittPt p (UnitFinAbbrev ι φ s) K) (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n))
    (hF : ∀ a ∈ F.support, weightVarTEqGtEq p n k τ a ≤ N) :
    ev K _ (teichmullerInvPow n k τ c x) (sumMemSupportMonomialAdd p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (sumMemSupportMonomialAdd p K n k hn τ N F) := by
  rw [sumMemSupportMonomialAdd, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : weightVarTEqGtEq p n k τ (a + Finsupp.single (inrInlZeroDef n hn) (N -
      weightVarTEqGtEq p n k τ a)) = N := by
    rw [weightVarTEqGtEq, map_add, ← weightVarTEqGtEq, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [teichmullerInv_monomial_eq_inv, hw]

omit [Fact p.Prime] in
private theorem sumMem_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : WittPt p (UnitFinAbbrev ι φ s) K) (hx : (x inrInlDef).coeff 0 = 1)
    (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :
    ev K _ x (sumMemSupportMonomialAdd p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [sumMemSupportMonomialAdd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x inrInlDef).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section Sec114

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem one_add_truncate_map {n : ℕ} (x : WittPt p (UnitFinAbbrev ι φ s) K)
    (hx : (x inrInlDef).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x inrInlDef) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x inrInlDef).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [eqGtZeroLtAnd, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [eqGtZeroLtAnd, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [eqGtZeroLtAnd, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, truncate_verschiebung_pow_eq]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem truncate_map_toRingHom_genPt {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : WittPt p (UnitFinAbbrev ι φ s) K) (hx : (x inrInlDef).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l) *
          sumMemRange8 (ι := ι) (φ := φ) (s := s) p K n (mulDefSupEq n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x inrInlDef) ^ mulDefSupEq n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := one_add_truncate_map (n := n) x hx
  refine ⟨_, ?_, h1 ▸ one_add_pow_mul hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, genPt, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [sumMemRange8, map_sum, map_mul, map_intCast, map_pow]

end Sec114

private theorem weightVar_le_pow_sub {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : Mon (fun _ : UnitFinAbbrev ι φ s => n))
    (h : wdeg p (fn96 n k τ) a ≤ E) : weightVarTEqGtEq p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (weightVarTEqGtEq p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * wdeg p (fn96 n k τ) a := by
    simp only [weightVarTEqGtEq, wdeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [fn96, absInlEqGtMulDef, varWt]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem fbar_intPt_fbar_eq {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : Alg (ModP.Fbar p) (fun _ : ι => n)}
    (hP : fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ P ∈
      wtLE p _ (ModP.Fbar p) (fn96 (s := s) n k τ) E)
    {z' : UnitFinAbbrev ι φ s → ℤ}
    (hz' : PowMulModEq q ((p : ℤ) ^ n) (absInlEq9 n k q J z u) (absInlEqGtDivMul n k q J τ z u) z')
    (h0 : ev (ModP.Fbar p) _ (intPt p (ModP.Fbar p) z')
      (powSubOne (s := s) p (ModP.Fbar p) n k hn τ E (fn173 (s := s) p
        (ModP.Fbar p) n k τ P)) = 0) :
    ev (ModP.Fbar p) _ (intPt p (ModP.Fbar p) z) P = 0 := by
  set K := ModP.Fbar p
  set I := divMulLog n k q J
  have ht : (q : ℤ) ^ I * z' inrInlDef ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' inrInlDef
  set c : K := (z' inrInlDef : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := intPt p K z'
  set x' := teichmullerInvPow n k τ c x
  have hx' : (x' inrInlDef).coeff 0 = 1 := by
    have hx0 : (x inrInlDef).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' inrInlDef)
    rw [teichmullerInv_coeff_eq_inv, hx0]
    simp [absInlEqGtMulDef, inrInlDef, hc]
  have hF0 : ev K _ x' (fn173 (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← sumMem_eq hn k τ (p ^ (n - 1) * E) x' hx',
      teichmullerInv_sumMem_eq_inv hn k τ _ c x (fn173 p K n k τ P) fun a ha =>
        weightVar_le_pow_sub hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [fn173, eq_map_toRingHom, eq_gt_eq_gt3 (w := intPt p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := truncate_map_toRingHom_genPt k τ x' hx' l
  have z1 : z' (Sum.inl l) ≡ z l * z' inrInlDef ^ mulDefSupEq n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * mulDefSupEq n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ mulDefSupEq n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' inrInlDef) ^ mulDefSupEq n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * mulDefSupEq n k τ l) * z' (Sum.inl l) *
          z' inrInlDef ^ mulDefSupEq n k τ l := by ring
      _ ≡ z l * z' inrInlDef ^ mulDefSupEq n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' inrInlDef) ^ mulDefSupEq n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ mulDefSupEq n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' inrInlDef : WittVector p K)) ^ mulDefSupEq n k τ l
    rw [map_mul, map_mul, truncate_wittVector_eq_truncate n z1, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end ExplicitBounds2.NSMulDefLe
