import Arithmetic.ExplicitBounds.Zero.FieldNumberFieldField
import Arithmetic.ExplicitBounds.NSAlgOfSize.SumMonomialExponents

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace FieldCharZeroAlgebra

def eqGtPderivTheoremFintype {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem derivation_mvPolynomial_div_not_mem_of_exists {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (eqGtPderivTheoremFintype T q).det else 0 := by
  refine ⟨fun k => ∑ l, (eqGtPderivTheoremFintype T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (eqGtPderivTheoremFintype T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (eqGtPderivTheoremFintype T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [eqGtPderivTheoremFintype, mul_comm] using h
  · simpa [eqGtPderivTheoremFintype, mul_comm, hkj, Ne.symm hkj] using h

theorem aeval_eqGt_det_ne {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : Not_memAevalEq T q x) :
    aeval x (eqGtPderivTheoremFintype T q).det ≠ 0 := by
  intro h8
  set M := (eqGtPderivTheoremFintype T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← h8, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, x2, fn94⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.sum_eq_sum_div_not_mem T _ fun l hl => by simp [w, hl]]
    have h9 := congrFun fn94 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, eqGtPderivTheoremFintype, Matrix.of_apply,
      Pi.zero_apply] at h9
    rw [← h9]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine x2 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def fn256 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def prodPowTheorem {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, fn256 T ρ h j ^ (β j : ℕ)

theorem bounded2_card_div_not_mem {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, Bounded2 g (ρ i)) (hh : Bounded2 g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (prodPowTheorem T ρ h β) := by
  have hgen : ∀ j, Bounded2 g (fn256 T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hg (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial
        _)
  have := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ
      (fun j => fn256 T ρ h j ^ (β j : ℕ)) fun j _ =>
    NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow (hgen j) (β j : ℕ))
  simpa [prodPowTheorem] using this

theorem subst_prodPow_eq_prod_elim_div_not_mem {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    NSAlgOfSize.NSAndJumpOne.subst p (prodPowTheorem T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => NSAlgOfSize.NSAndJumpOne.subst p (ρ i))
      (fun o : Option T => o.elim (NSAlgOfSize.NSAndJumpOne.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [NSAlgOfSize.NSAndJumpOne.subst, prodPowTheorem, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [fn256]

def factorRel {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem bounded2_add_card_mul {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, Bounded2 b (y β)) :
    Bounded2 (b + card J * D + card (J → Fin (D + 1))) (factorRel y) := by
  have h8 : ∀ β : J → Fin (D + 1), Bounded2 (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (hy β) _) (h8 β)
  simpa [factorRel] using this

theorem subst_factorRel_eq_sumMonomial {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    NSAlgOfSize.NSAndJumpOne.subst p (factorRel y) =
        NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.sumMonomialExponents fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.sumMonomialExponents _),
      NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.aeval_sumMonomial_eq_sum]
  simp only [factorRel, map_sum, map_mul, map_prod, map_pow, NSAlgOfSize.NSAndJumpOne.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def elimEqGtInlElim {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def sumAlgEquivRenameCoeff {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename elimEqGtInlElim V)).coeff β

theorem map_aeval_elim_eq_gt_mvPolynomial_algHom {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename elimEqGtInlElim V)) = sumAlgEquiv κ N O (NSAlgOfSize.NSAndJumpOne.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add P Q hP hQ =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [elimEqGtInlElim]

theorem subst_sumAlg_eq_sumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : NSAlgOfSize.NSAndJumpOne.subst p (sumAlgEquivRenameCoeff V β) = (sumAlgEquiv κ N O
        (NSAlgOfSize.NSAndJumpOne.subst p V)).coeff β := by
  rw [← map_aeval_elim_eq_gt_mvPolynomial_algHom, coeff_map]
  rfl

theorem eval_map_toRingHom_sumAlgEquiv_eq_aeval {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem sumAlgEquiv_coeff_ne_zero {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : Not_memAevalEq T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (h6 : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have h8 : W' ≠ 0 := fun h => h6 ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, x2⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 h8)
  obtain ⟨arg78, x3⟩ := derivation_mvPolynomial_div_not_mem_of_exists T q
  have key := NSAlgOfSize.NS17.Pred13.commRing10 (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (eqGtPderivTheoremFintype T q).det arg78 (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_eqGt_det_ne T q x hx) x3
    (by rw [hW', eval_map_toRingHom_sumAlgEquiv_eq_aeval]; exact hW)
        (fun β' hβ' => x2 β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem mul_pow_add_pow_add_pow {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : Pred28 a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, x2⟩, EqOneAndEqOne⟩ := hS
  have h8 : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (x2 b)
  have h9 : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := h8 b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h10 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := h8 g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using h8 g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (h8 M L _ le_rfl (by nlinarith))
  have h11 : G M ≤ G (G M) := by have := h9 (G M); omega
  have h14 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have x3 := hmono hg₁
    have := h9 (G (G M))
    change _ ≤ G (G (G M))
    omega
  have fn99 : id ≤ G := fun b => by have := h9 b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le fn99 (show 4 ≤ 9 by norm_num) g).trans (EqOneAndEqOne g))

end FieldCharZeroAlgebra

open FieldCharZeroAlgebra in
theorem predImp15 : PredImpFieldFintype := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have h8 : ∀ i, Bounded2 (g + 1) (ρ i) :=
      fun i => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (Nat.le_succ g) (hρ i)
  have hh₀ : Bounded2 (g + 1) h := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (Nat.le_succ g) hh
  have tendstoAtTop : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have h9 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (prodPowTheorem T ρ h β) :=
      fun β => by
    simpa [tendstoAtTop] using bounded2_card_div_not_mem T ρ h (Nat.le_add_left 1 g) h8 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.sumAlgEquivRenameSwap (prodPowTheorem T ρ h β)).coeff
        m with hA
  have h10 : ∀ m β, aeval p (A m β) = (NSAlgOfSize.NSAndJumpOne.subst p (prodPowTheorem T ρ h β)).coeff
      m :=
    fun m β => (NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.subst_coeff_eq_aeval_coeff _ _ _).symm
  have h11 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, tendstoAtTop]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, x2⟩ := NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.ne_zero_and_sum_eq_zero
      (fun β => NSAlgOfSize.NSAndJumpOne.subst p (prodPowTheorem T ρ h β)) n
    (fun β m i
        hi => by
          rw [NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.subst_coeff_eq_aeval_coeff,
              NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.sumAlg_coeff_eq_zero _ m i
                  ((h9 β).1.trans_lt hi),
                          map_zero])
    h11
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) x2
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h10, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, h14⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (Nat.le_add_left _ _)
          (NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.bounded2_sumAlg_coeff (h9 β) m)) hex
  have hsum : ∑ β, aeval p (y β) • NSAlgOfSize.NSAndJumpOne.subst p (prodPowTheorem T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← h14 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h10, mul_comm]
  have h6 : NSAlgOfSize.NSAndJumpOne.subst p (factorRel y) ≠ 0 := by
    rw [subst_factorRel_eq_sumMonomial]
    exact NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.sumMonomial_ne_zero
        fun h0 => hβ₀ (congrFun h0 β₀)
  have h15 : aeval (Sum.elim (fun j : {i // i ∉ T} => NSAlgOfSize.NSAndJumpOne.subst p (ρ j))
      fun o : Option T => o.elim (NSAlgOfSize.NSAndJumpOne.subst p h) fun t =>
          X (t : ι)) (NSAlgOfSize.NSAndJumpOne.subst p (factorRel y)) = 0 := by
    rw [subst_factorRel_eq_sumMonomial, NSAlgOfSize.NSAndJumpOne.LiftImpFieldNumberImpFieldNumber.aeval_sumMonomial_eq_sum, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_prodPow_eq_prod_elim_div_not_mem]
  obtain ⟨β, h16, h17⟩ := sumAlgEquiv_coeff_ne_zero T
      (fun i => NSAlgOfSize.NSAndJumpOne.subst p (ρ i)) x _ hx _ h6 h15
  refine ⟨sumAlgEquivRenameCoeff (factorRel y) β, ?_, ?_, ?_⟩
  · have h18 := mul_pow_add_pow_add_pow hS hcard hD
    have hb := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sumAlgEquiv_coeff
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (bounded2_add_card_mul y hyb) elimEqGtInlElim) β
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, tendstoAtTop] at h18 ⊢
    exact h18
  · rw [subst_sumAlg_eq_sumAlgEquiv]
    exact h16
  · have h19 :
      (fun o : Option T => o.elim (aeval x (NSAlgOfSize.NSAndJumpOne.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (NSAlgOfSize.NSAndJumpOne.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [subst_sumAlg_eq_sumAlgEquiv, h19]
    exact h17

end ExplicitBounds2.NS393.Zero4
