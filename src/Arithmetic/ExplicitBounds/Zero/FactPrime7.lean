import Arithmetic.ExplicitBounds.Zero.HoldsWithBoundIntCriterionCriterionBound
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.OneTheoremImp
import Arithmetic.ExplicitBounds.NSAlgAlgEq.ElimOneGenPt

open MvPolynomial
noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 CoreLib.JetTheory.Jet
open Arithmetic2.AuxPoly (auxDegree)

private theorem mul_le_add_pow (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem auxDegree_add_one_add {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    auxDegree (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ addPowAdd a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have h8 : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have h9 : auxDegree (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold auxDegree
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have h10 : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have h11 : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h14 : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h14.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := h11
  have h6 : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have x2 := mul_le_add_pow (s + 1) m
    have h15 : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h16 : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc auxDegree (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h6
    _ = addPowAdd a k := by rw [hA]; rfl

private theorem le_pow10 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : G b ≤ G^[9] b := by
  have fn99 : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : addPowAdd a x ≤ G x := hG.2 x
    unfold addPowAdd at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le fn99 8 (G b)

private theorem rename_mem_wtEq {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : NSEq.AlgEqGt K n σ} (hA : A ∈ wtEq
        p _ K 1 γ) :
    rename (NSEqGtTeichmuller.oneTheoremImp n e) A ∈ wtEq p _ K 1 γ := by
  refine mem_wtEq_dep_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := NSEqGtTeichmuller.eq_mapDomain_oneTheorem he hb
  rw [NSEqGtTeichmuller.wdeg_mapDomain_oneTheorem_eq, Pi.one_comp]
  exact mem_wtEq_dep_iff.1 hA a ha

private theorem eqGt_mem_spanAbs_eqGt {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : NSEq.AlgEqGt K n σ} (hR : R ∈
        spanAbsExistsMonDep p c A) :
    NSEq.eqGt10 p K n e R ∈ spanAbsExistsMonDep p c (NSEq.eqGt10 p K n e A) := by
  have hle : spanAbsExistsMonDep p c A ≤ (spanAbsExistsMonDep p c (NSEq.eqGt10 p K n e A)).comap (NSEq.eqGt10 p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      NSEqGtTeichmuller.eqGt_eq_mapDomain_oneTheorem p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [NSEqGtTeichmuller.wdeg_mapDomain_oneTheorem_eq, Pi.one_comp]
    exact hI
  exact hle hR

theorem factPrime35 : FactPrimeImpFactPrimeImpPred := by
  intro clear elim a G G' h8 s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := auxDegree (s + 1) m ((m + 1) * k + 1) with x2
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (auxDegree_add_one_add hsn).trans
      ((h8.1.2 k).trans ((le_pow10 h8.1 k).trans (h8.2 k))),
    fun p _ hp K _ _ _ Q x3 x4 => ?_⟩
  classical
  obtain ⟨Qs, h9, x5⟩ := clear p K (Fin s) (m + 1) k Q hn x4
  have h10 : ev K _ (NSAlgAlgEq.elimOneGenPt p K s (m + 1)) Qs = Q := by
    have h1 := x5 (NSEq.AlgEqGt K (m + 1) (Fin s)) 1 (genPt p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, genPt_eq] at h1
    exact h1
  have h11 : Qs ≠ 0 := fun h => x3 (by rw [← h10, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have h14 : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have h15 :
      NSEq.eqGt10 p K (m + 1) (finSuccEquiv s) (NSEq.eqGt10 p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [NSEqGtTeichmuller.eqGt_eq_rename_oneTheorem, NSEqGtTeichmuller.eqGt_eq_rename_oneTheorem, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [NSEqGtTeichmuller.oneTheoremImp]) rfl)
  have h16 : NSEq.eqGt10 p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    h11 (by rw [← h15, h0, map_zero])
  have h17 : NSEq.eqGt10 p K (m + 1) (finSuccEquiv s).symm Qs ∈ wtEq p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [NSEqGtTeichmuller.eqGt_eq_rename_oneTheorem]
    exact rename_mem_wtEq he h9
  obtain ⟨h', δ, x6, x7, h18, x8⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (NSEq.eqGt10 p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) h16 h17 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with x9
  have oneAddListHeight2_2 : h ≠ 0 := fun h0 =>
    x6 ((rename_injective _ h14).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := x7.rename_isHomogeneous
  have h19 : inclOf p (fun _ : Option (Fin s) => m + 1) K h ∈
      spanAbsExistsMonDep p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := eqGt_mem_spanAbs_eqGt (p := p) (K := K) (n := m + 1) h14 x8
    rw [h15, NSEqGtTeichmuller.eqGt_inclOf_eq_inclOf] at h1
    convert h1 using 2
    push_cast
    ring
  have x10 := mem_span_abs_exists h9 (inclOf_dep_mem_wtEq (fun _ => hn) hhom) h19
  obtain ⟨x11, hG⟩ : ∃ x11 : Set (NSEq.AlgEqGt K (m + 1) (Fin s)), x11 = {x | ∃ J : Mon
      fun _ : Fin s => m + 1,
      wdeg p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ wtLE p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : Mon fun _ : Option (Fin s) => m + 1, wdeg p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ wtLE p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (NSAlgAlgEq.elimOneGenPt p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          x11 := by
    intro I hI A hA
    have hw := NSAlgAlgEq.weight_pow_le_mul (p := p) hn hI
    obtain ⟨t, cf, h6, hcf⟩ := NSAlgAlgEq.weight_pow_le_weight (k := k) x5 I
    rw [map_mul, h6, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h20 : cf J = 0
    · rw [h20, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J h20
    have hA' : A ∈ wtLE p _ K 1 (κ : ℝ) :=
      mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hA a ha).trans (by exact_mod_cast h18)
    have h1 : cf J ∈ wtLE p _ K 1 ((c : ℕ) : ℝ) := NSAlgAlgEq.mem_wtLE_one hn hcF
        (hJI.trans hw)
    have h2 := mul_mem_wtLE_dep_add h1 (NSAlgAlgEq.elimOne_mem_wtLE_one hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (NSAlgAlgEq.wdeg_one_le hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (NSAlgAlgEq.elimOneGenPt p K s (m + 1)) A,
      mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (NSAlgAlgEq.elimOneGenPt p K s (m + 1)) (inclOf p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K x11 := by
    refine (Submodule.span_le
      (p := (Submodule.span K x11).comap (ev K _ (NSAlgAlgEq.elimOneGenPt p K s (m +
          1))).toLinearMap)).2 ?_ x10
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [NSAlgAlgEq.elimOne_inclOf_option_fin hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mon fun _ : Fin s => m + 1, wdeg p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ wtLE p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : NSEq.AlgEqGt K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J tendstoAtTop A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, NSAlgAlgEq.aevalOne K s h,
          NSAlgAlgEq.aevalOne_ne_zero hhom oneAddListHeight2_2,
    (NSAlgAlgEq.aevalOne_totalDegree_le hhom).trans (h18.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨tendstoAtTop i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end ExplicitBounds2.NS393.Zero4
