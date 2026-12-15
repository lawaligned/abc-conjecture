import Arithmetic.ExplicitBounds.NSEq.RingHomAlgebraMap
import Arithmetic.ExplicitBounds.NSEq.LtAbsElim
import Arithmetic.ExplicitBounds.NSEq.NatDegreeAddMulAdd
import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev
section

namespace ExplicitBounds2.NSEq.FinImpStructAddOne
open MvPolynomial IntermediateField FiniteDimensionalFinImpLe

def addMulAdd5 (b : ℕ) : ℕ := b + b * (b + 1)

def addMulAddOneDef (b : ℕ) : ℕ := addMulAdd5 b + b * addMulAdd5 b + 1

def mulAddOneMulAddMul (b : ℕ) : ℕ := (b * b + 1) * addMulAddOneDef b + (b * b + 1) + 1

def addMulMulAdd (b : ℕ) : ℕ := addMulAdd5 b * b + b + addMulAddOneDef b

def mulAddMulAddAddMul (b : ℕ) : ℕ :=
  b * (b * b * (addMulMulAdd b + mulAddOneMulAddMul b) + b * b) + 3 * b + (addMulAdd5 b * b + b)

private theorem addMul_le_addMul2 (b : ℕ) : addMulAdd5 b ≤ addMulAddOneDef b := by
  unfold addMulAddOneDef
  omega

private theorem sub_mul_natAbs_le {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b)
    (hx : x.natAbs ≤ X ^ b) (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

private theorem add_sum_mul_natAbs {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ}
    (hX : 2 ≤ X) (hs : s ≤ b) (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : ∀ i, (y i).natAbs ≤ X ^ b) : (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hsum : (∑ i, (e i : ℤ) * y i).natAbs ≤ s * (b * X ^ b) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    simpa [Int.natAbs_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.mul_le_mul (he i) (hy i)
  have hb : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have x2 := Nat.mul_le_mul_right (b * X ^ b) hs
  calc (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ b + s * (b * X ^ b) :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hsum)
    _ ≤ (b + 1) * (b + 1) * X ^ b := by nlinarith
    _ ≤ X ^ b * X ^ b * X ^ b := by gcongr
    _ = X ^ (3 * b) := by ring

private theorem pow_mul_natAbs_le {X B m b : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b) (hm : m ≤ b) : (h ^ m * c).natAbs ≤ X ^ (B * b + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add, pow_mul]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans (Nat.pow_le_pow_right (by positivity) hm))
    hc

private theorem minpoly_mvPolynomial_eval₂_aeval {s : ℕ} (χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp algebraMapMvPolynomialDef = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integralClosureMvPolynomialAlgebraicClosure s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mvPolynomialFinAbbrev s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem pow_add_sum_mem {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem nonempty_struct_add_one (hSC : MvPolynomialLeImpPredImp) (l2 : LeImpRingHomImpLe) (f3 : FinImpExistsRingHomEq)
    (p3 : PolynomialLeImp)
    (h6 : PolynomialRingHomMonic) (arg45 : FiniteDimensionalMemLe) {G : ℕ → ℕ} (hG : ∀ b, mulAddMulAddAddMul b ≤ G b)
    {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : Struct43 X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : ExistsMvPolynomialFin X b S.fn150) : Nonempty (Struct43 X (G b) s (r + 1) a) := by
  obtain ⟨H, x2, hHs, h8⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have x3 := hG b
  have h9 : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans x3
  have h10 : addMulAdd5 b * b + b ≤ G b := (Nat.le_add_left _ _).trans x3
  have hbound : ∀ β, β ≤ addMulMulAdd b + mulAddOneMulAddMul b → (s + 1) * (b * b * β + b * b) ≤ G b :=
    fun β hβ =>
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
        (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans x3)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := le_totalDegree_and_ne H x2
  have h11 : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨h14, x4⟩ := natDegree_add_mul_add hSC e H hX h11 hHs
  have h15 := eqGt_eval₂_aeval_eq e H S.fn150
  rw [h8] at h15
  set t' : Fin s → ℚ := fun i => S.fn150 i.succ - e i * S.fn150 0 with ht'
  have h16 : h₀.natAbs ≤ X ^ addMulAdd5 b := by
    have h := h14.2 (eq_gt e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact natAbs_le_pow h
  have hD : 1 ≤ (eq_gt e H).natDegree := by
    by_contra h0
    have h17 : (eq_gt e H).natDegree = 0 := by omega
    have hc0 : (eq_gt e H).coeff 0 = C h₀ := by rw [← h17, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h17, hc0, Polynomial.eval₂_C] at h15
    exact hh₀ (by simpa using h15)
  obtain ⟨χ, h18⟩ := f3 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp algebraMapMvPolynomialDef = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp algebraMapMvPolynomialDef).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [h18]
  have h19 : ∀ c : ℤ, χ (algebraMapMvPolynomialDef (C c)) = (c : ℂ) := fun c => by
    rw [← RingHom.comp_apply, hχ]
    simp
  have h20 : eq_gt e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (eq_gt e H)).map algebraMapMvPolynomialDef).Monic :=
    (Polynomial.monic_integralNormalization h20).map _
  have h22 : (χ.comp algebraMapMvPolynomialDef) (eq_gt e H).leadingCoeff = (h₀ : ℂ) := by
    rw [hlc, RingHom.comp_apply, h19]
  have h24 : (((Polynomial.integralNormalization (eq_gt e H)).map algebraMapMvPolynomialDef).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.fn150 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← h22,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂,
      h15, map_zero, mul_zero]
  obtain ⟨τ, x5, h25⟩ := h6 s _ χ _ hqm h24
  have r3 : RingHomOneLe X (addMulAddOneDef b) τ := by
    refine p3 X (addMulAdd5 b + b * addMulAdd5 b) s _ τ hX hqm (fun j => ?_) x5
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]
      exact ringHom_one_integralClosure hX _
    · rw [hlc, map_mul, map_pow]
      refine ringHom l2 hX (ringHom_add_mul l2 hX (ringHom_algebraMap2 l2 hX (h14.2 j))
        (ringHom_mul_pow l2 hX (ringHom_algebraMap2 l2 hX (pred_mvPolynomial2 (σ := Fin s) h16)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h26 : (((Polynomial.integralNormalization (eq_gt e H)).map algebraMapMvPolynomialDef).map
      (integralClosureMvPolynomialAlgebraicClosure s).val.toRingHom).natDegree ≤ b :=
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
      (Polynomial.natDegree_integralNormalization.trans_le x4)
  have h27 : ∀ y : integralClosureMvPolynomialAlgebraicClosure s, (integralClosureMvPolynomialAlgebraicClosure s).val.toRingHom y = (y : algebraicClosureFractionRingAbbrev s) := fun _ => rfl
  obtain ⟨x6, -, x7, x8, h28⟩ := le_and_mem_and
    (⊥ : IntermediateField (fractionRingMvPolynomialAbbrev s) (algebraicClosureFractionRingAbbrev s)) b (τ : algebraicClosureFractionRingAbbrev s) _ (hqm.map _) h26
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, h27, algebraMap_integralClosure_algebraicClosure_eq2]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map x5)
  rw [IntermediateField.finrank_bot, one_mul] at h28
  have r4 : RingHomOneLe X (addMulMulAdd b) (algebraMapMvPolynomialDef (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    ringHom_add_mul l2 hX (ringHom_algebraMap2 l2 hX
      (pred_mvPolynomial2 (pow_mul_natAbs_le hX h16 S.scaleNeZero.2 (by omega)))) r3
  have h29 : ((algebraMapMvPolynomialDef (C (h₀ ^ (b - 1) * S.scale)) * τ : integralClosureMvPolynomialAlgebraicClosure s) : algebraicClosureFractionRingAbbrev s) ∈ x6 := by
    rw [MulMemClass.coe_mul, algebraMap_integralClosure_algebraicClosure_eq2]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) x7
  have h30 : χ (algebraMapMvPolynomialDef (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.fn150 0) := by
    have h33 : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [map_mul, h19, h25, map_mul, map_mul, map_pow, map_intCast, map_intCast, h33]
    push_cast
    ring
  have h34 : ∀ j : Fin r, ∃ y : integralClosureMvPolynomialAlgebraicClosure s, RingHomOneLe X (mulAddOneMulAddMul b) y ∧
      (∃ E : IntermediateField (fractionRingMvPolynomialAbbrev s) (algebraicClosureFractionRingAbbrev s), (y : algebraicClosureFractionRingAbbrev s) ∈ E ∧
        FiniteDimensional (fractionRingMvPolynomialAbbrev s) E ∧ Module.finrank (fractionRingMvPolynomialAbbrev s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨h35, hMs, h36⟩ := S.eqnMonicAnd j
    generalize S.eqn j = M at h35 hMs h36
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at h36 ⊢
    have h37 : M.eval₂ (aeval S.fn150).toRingHom (S.scale * u) = 0 := h36
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h35.coeff_natDegree, map_one,
      one_mul] at h37
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h37
    have hz : ∀ k : ℕ, ∃ z : integralClosureMvPolynomialAlgebraicClosure s,
        RingHomOneLe X ((b * (M.natDegree - k) + 1) * addMulAddOneDef b + (b * (M.natDegree - k) + 1)) z ∧
        (z : algebraicClosureFractionRingAbbrev s) ∈ (fractionRingMvPolynomialAbbrev s)⟮(τ : algebraicClosureFractionRingAbbrev s)⟯ ∧
        ∀ (χ' : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (eq_gt e (M.coeff k)).eval₂ (χ'.comp algebraMapMvPolynomialDef) c := by
      intro k
      obtain ⟨x9, h38⟩ := natDegree_add_mul_add hSC e (M.coeff k) hX h11 (hMs.2 k)
      refine eq_pow_mul_eval₂_of_exists_integralClosure l2 hX _ (x9.mono hX1 le_rfl (addMul_le_addMul2 b)) ?_ h₀
        (h16.trans (Nat.pow_le_pow_right hX1 (addMul_le_addMul2 b))) τ r3
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact h38.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', h35.coeff_natDegree]
          simp [eq_gt]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']
          simp [eq_gt]
    choose z h39 h40 h41 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at h37 h39 h41 hnb
    have h42 : ∀ k, χ (z k) =
        algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.fn150 (M.coeff k)) := by
      intro k
      rw [h41 k χ _ h25, hχ, ← Polynomial.hom_eval₂, ht', eqGt_eval₂_aeval_eq, map_mul, map_pow,
        map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.fn150 (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k
        = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.fn150 (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k =
            (h₀ : ℚ) ^ (b * n) * (aeval S.fn150 (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hk)
        rw [show k + m + 1 - k = m + 1 by omega]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, mul_pow, mul_pow, ← pow_mul, mul_comm b n,
        mul_assoc, ← mul_add, add_comm, ← mul_pow, h37, mul_zero]
    set Q : Polynomial (integralClosureMvPolynomialAlgebraicClosure s) :=
      Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k with hQ
    have h43 : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 :=
      pow_add_sum_mem n z
    have h44 : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [h43, ite_eq_right (by omega), ite_eq_right (by omega)]
    have m2 : Q.Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h44 (by rw [h43, ite_eq_left rfl])
    have h45 : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, h42]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, x10, x11⟩ := h6 s Q χ _ m2 h45
    refine ⟨y, ?_, ?_, x11⟩
    · refine p3 X ((b * b + 1) * addMulAddOneDef b + (b * b + 1)) s Q y hX m2 (fun k => ?_) x10
      rw [h43]
      split_ifs
      · exact ringHom_one_integralClosure hX _
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact ringHom l2 hX (h39 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact ringHom_zero_integralClosure hX _
    · have hle : (fractionRingMvPolynomialAbbrev s)⟮(τ : algebraicClosureFractionRingAbbrev s)⟯ ≤ x6 := IntermediateField.adjoin_simple_le_iff.mpr x7
      obtain ⟨E, -, h46, h47, hE⟩ := le_and_mem_and x6 n (y : algebraicClosureFractionRingAbbrev s)
        (Q.map (integralClosureMvPolynomialAlgebraicClosure s).val.toRingHom) (m2.map _) (Polynomial.natDegree_map_le.trans h44)
        (fun k => by
          rw [Polynomial.coeff_map, h43]
          split_ifs
          · rw [map_one]
            exact one_mem _
          · rw [h27]
            exact hle (h40 k)
          · rw [map_zero]
            exact zero_mem _)
        (Polynomial.IsRoot.map x10)
      exact ⟨E, h46, h47, hE.trans (Nat.mul_le_mul h28 hnb)⟩
  choose x12 x13 x14 h48 using h34
  have h49 : (fun j : Fin s =>
      ∑ l, (((ltAbsElim (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [ltAbs_eq_mul_inl, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have x15 : ∑ l, (((ltAbsElim (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l =
      S.fn150 0 := by
    simp only [ltAbs_eq_mul_inr, Fin.cons_zero]
    rfl
  have h50 : ∀ j : Fin r,
      ∑ l, (((ltAbsElim (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
        ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by
    simp only [ltAbs_eq_mul_inr, Fin.cons_succ]
  refine ⟨{
    left := ltAbsElim (r := r) e * S.left
    right := S.right * ltAbsElimConsSingle (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    scaleNeZero := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.scaleNeZero.1,
      (pow_mul_natAbs_le hX h16 S.scaleNeZero.2 le_rfl).trans (Nat.pow_le_pow_right hX1 h10)⟩
    eqn := Fin.cons (minpoly (mvPolynomialFinAbbrev s) (algebraMapMvPolynomialDef (C (h₀ ^ (b - 1) * S.scale)) * τ))
      fun j => minpoly (mvPolynomialFinAbbrev s) (x12 j)
    eqnMonicAnd := fun i => ?_ }⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.left, S.inv.1, Matrix.one_mul,
      ltAbs_eq_mul_ltAbs]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ltAbsElimConsSingle e), ltAbs_eq_mul_ltAbs_eq_one,
      Matrix.one_mul, S.inv.2.1]
  · rintro (i | j) l
    · rw [ltAbs_eq_mul_inl]
      exact (sub_mul_natAbs_le hX (h11 i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [ltAbs_eq_mul_inr]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · rintro l (i | j)
    · rw [mul_ltAbs_eq_inl]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [mul_ltAbs_eq_inr]
        exact (add_sum_mul_natAbs hX (by omega) h11 (S.inv.2.2.2 _ _)
          (fun _ => S.inv.2.2.2 _ _)).trans (Nat.pow_le_pow_right hX1 h9)
      · rw [mul_ltAbs_eq_inr_succ_eq_inr]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      (fun j => ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩) i
    · exact (@arg45 X (addMulMulAdd b) (b * b) s x6 x8 _ h29 hX
        (h28.trans (Nat.le_mul_of_pos_left b hb)) r4).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_right _ _))
    · rw [Fin.cons_zero, h49, x15, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.fn150 0 =
        (h₀ : ℚ) ^ b * S.scale * S.fn150 0 by push_cast; ring]
      exact minpoly_mvPolynomial_eval₂_aeval χ t' hχ _ _ h30
    · obtain ⟨E, h46, h47, hE⟩ := x14 j
      exact (@arg45 X (mulAddOneMulAddMul b) (b * b) s E h47 _ h46 hX hE (x13 j)).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_left _ _))
    · rw [Fin.cons_succ, h49, h50, show ((h₀ ^ b * S.scale : ℤ) : ℚ) *
          ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
        (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
      exact minpoly_mvPolynomial_eval₂_aeval χ t' hχ _ _ (h48 j)

end ExplicitBounds2.NSEq.FinImpStructAddOne

namespace ExplicitBounds2.NSEq
open FinImpStructAddOne

theorem mvPolynomial22 : MvPolynomialImpLeImp :=
  fun hSC l2 f3 p3 _ h6 _ arg45 => ⟨mulAddMulAddAddMul, fun _ _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
    nonempty_struct_add_one hSC l2 f3 p3 h6 arg45 hG S hd hX hdb hrel⟩

end ExplicitBounds2.NSEq
