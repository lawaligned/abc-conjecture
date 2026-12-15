import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldNumberFieldFintype
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial NumberField _root_.AbcStatement2 Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4
open Fintype (card)

namespace NSAddPowLe

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.Def K F)

theorem eq256 (y : z.A) : z.val y = z.φ y := by
  simp [Arithmetic2.V.Def.val]

theorem zero_eq_zero4 : z.val 0 = 0 := by
  simpa using eq256 z 0

theorem mul_eq_mul5 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := eq256 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← eq256, ← eq256] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def eval₂HomCastRingHomElim {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def eval₂HomAlgebraMapCodRestrict {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem comp_eval₂HomCastRingHomElim_eq_field2 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval₂HomCastRingHomElim z hF c u hu) = field3 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval₂HomCastRingHomElim, field3]
  · rintro (k | i) <;> simp [eval₂HomCastRingHomElim, field3]

theorem comp_eval₂HomCastRingHomElim_eq_field {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval₂HomCastRingHomElim z hF c u hu) = field3 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [eval₂HomCastRingHomElim, field3]
  · rintro (k | i)
    · simp only [eval₂HomCastRingHomElim, RingHom.comp_apply, field3, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← eq256]
      exact (hF _).2
    · simp only [eval₂HomCastRingHomElim, RingHom.comp_apply, field3, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← eq256]

theorem comp_eval₂HomAlgebraMapCodRestrict_eq_aeval2 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval₂HomAlgebraMapCodRestrict z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [eval₂HomAlgebraMapCodRestrict]
  · intro i; simp [eval₂HomAlgebraMapCodRestrict]

theorem comp_eval₂HomAlgebraMapCodRestrict_eq_aeval {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval₂HomAlgebraMapCodRestrict z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [eval₂HomAlgebraMapCodRestrict, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← eq256]
    exact (hF f).2
  · intro i
    simp only [eval₂HomAlgebraMapCodRestrict, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← eq256]

theorem field_algebraMap_comp_mem_and_field_algebraMap {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    field3 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (field3 (algebraMap F K ∘ c) u
        P) =
        field3 c (z.val ∘ u) P := by
  have e1 : field3 (algebraMap F K ∘ c) u P = (eval₂HomCastRingHomElim z hF c u hu P : K) :=
    (RingHom.congr_fun (comp_eval₂HomCastRingHomElim_eq_field2 z hF c u hu) P).symm
  refine ⟨e1 ▸ (eval₂HomCastRingHomElim z hF c u hu P).2, ?_⟩
  rw [e1, eq256, ← RingHom.comp_apply, comp_eval₂HomCastRingHomElim_eq_field z hF c u hu]

theorem field_algebraMap_comp_mem {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    field8 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (field8 (algebraMap F K ∘ c) u Θ q) = field8 c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (eval₂HomCastRingHomElim z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (field3 (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← comp_eval₂HomCastRingHomElim_eq_field2 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (field3 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← comp_eval₂HomCastRingHomElim_eq_field z hF c u hu]
    · simp [ψ, eq256 z ⟨Θ, hΘ⟩]
  have e1 : field8 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, eq256, ← RingHom.comp_apply, h2]
  rfl

theorem eval₂_aeval_toRingHom_mem {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
  let ψ := Polynomial.eval₂RingHom (eval₂HomAlgebraMapCodRestrict z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (comp_eval₂HomAlgebraMapCodRestrict_eq_aeval2 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (comp_eval₂HomAlgebraMapCodRestrict_eq_aeval z hF u hu) p
    · simp [ψ, eq256 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, eq256, ← RingHom.comp_apply, h2]
  rfl

end Point

section Sec79
variable {γ σ F : Type} [Field F]

theorem field_eq_aeval_elim {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    field3 c x P = aeval (Sum.elim c x) P := by
  rw [field3, aeval_def, algebraMap_int_eq]
  rfl

theorem field_rename_map_eq {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : field3 c x (rename (Sum.map j id) P) = field3 (c
        ∘ j) x P := by
  rw [field_eq_aeval_elim, field_eq_aeval_elim, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_subst_eq {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (NSAlgOfSize.NSAndJumpOne.subst c P) = field3 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [NSAlgOfSize.NSAndJumpOne.subst, field3]
  | add p q hp hq => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [field3]

theorem aeval_subst_eq_field (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (NSAlgOfSize.NSAndJumpOne.subst c P) = field3 c u P :=
  aeval_subst_eq c u P

theorem subst_algebraMap_comp_eq_map_algebraMap_subst {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    NSAlgOfSize.NSAndJumpOne.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (NSAlgOfSize.NSAndJumpOne.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem notMem_eq_gt_subst2 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : Not_memAevalEq T (fun i => NSAlgOfSize.NSAndJumpOne.subst (algebraMap F K ∘ c) (ρ i)) x) :
        Not_memAevalEq T (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x := by
  simpa only [Not_memAevalEq, subst_algebraMap_comp_eq_map_algebraMap_subst, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end Sec79

section Sec6
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem index_eq (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def elimEqGtInlElim : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def aevalElimEqGtToRingHom {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def fn57 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (elimEqGtInlElim e) P)).map (aevalElimEqGtToRingHom c)

theorem aeval_eq_gt_elim_eq_gt_index {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (NSAlgOfSize.NSAndJumpOne.subst c P) =
        (fn57 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, fn57, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        fn57] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        fn57] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [elimEqGtInlElim, aevalElimEqGtToRingHom, optionEquivLeft_X_some]
    · simp [elimEqGtInlElim, aevalElimEqGtToRingHom, optionEquivLeft_X_none]
    · simp [elimEqGtInlElim, aevalElimEqGtToRingHom, optionEquivLeft_X_some]

end Sec6

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem existsMv4 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : ExistsMvPolynomialNeZeroAnd d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : ExistsMvPolynomialNeZeroAnd d' r' t :=
  let ⟨H, h0, h6, hc, fn94⟩ := h
  ⟨H, h0, h6.trans hd, fun α => (hc α).trans hr, fn94⟩

theorem existsMv_add_one_mul (relation : FieldNumberFieldFintype2) (z : Arithmetic2.V.Def K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded2 g P) (hP0 :
        NSAlgOfSize.NSAndJumpOne.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (NSAlgOfSize.NSAndJumpOne.subst c P) = 0) :
    ExistsMvPolynomialNeZeroAnd g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set AdmissibleWtAndNot_mem := fn57 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [index_eq]
  have hgen : AdmissibleWtAndNot_mem.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_eq_gt_elim_eq_gt_index, hw]
    exact hrel
  have h8 : AdmissibleWtAndNot_mem ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_eq_gt_elim_eq_gt_index e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (index_eq e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := AdmissibleWtAndNot_mem.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ AdmissibleWtAndNot_mem :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h9 : AdmissibleWtAndNot_mem.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h8
  have h10 : R.coeff 0 = AdmissibleWtAndNot_mem.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have h11 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, h14⟩ := eval₂_aeval_toRingHom_mem z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [h11, zero_eq_zero4, hxe, hyv, Polynomial.eval₂_at_zero, h10] at h14
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (elimEqGtInlElim e) P)).coeff k
  have hq : AdmissibleWtAndNot_mem.coeff k = NSAlgOfSize.NSAndJumpOne.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact h9
  · rw [← hq]
    simpa using h14.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem add_pow_le9 (hG : MonotoneAndAddPow a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold addPowAdd
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem le89 (hG : MonotoneAndAddPow a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (add_pow_le9 hG b)

theorem le_pow7 (hG : MonotoneAndAddPow a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((le89 hG _).trans' (by omega))

theorem pow_le_pow3 (hG : MonotoneAndAddPow a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (le_pow7 hG d b')

theorem mul_one_add_mul (hG : MonotoneAndAddPow a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (add_pow_le9 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem mul_one_le_mul_one {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem natDegree6 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : NatDegreeLeAndBounded2Coeff g q) : NatDegreeLeAndBounded2Coeff g' q :=
  ⟨hq.1.trans h, fun k => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 h (hq.2 k)⟩

theorem andAnd3 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (fn94 : AndAnd g 𝓜 I) : AndAnd g' 𝓜 I :=
  ⟨fn94.1, fn94.2.1, fn94.2.2.1.trans h, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 h fn94.2.2.2.1,
      natDegree6 h fn94.2.2.2.2.1,
    fun f => natDegree6 h (fn94.2.2.2.2.2.1 f), fun β =>
        NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 h (fn94.2.2.2.2.2.2 β)⟩

theorem zero_le5 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem quotOfSize_add_one_pow {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded2 N θ) (n2 : NatDegreeLeAndBounded2Coeff N el) (hdl : Bounded2 N dl) {v : F}
    (hD : field3 c (x ∘ e) dl ≠ 0)
    (fn94 : field3 c (x ∘ e) dl * v = field8 c (x ∘ e) (field3 c x θ) el)
             :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h8 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = field3 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, field_eq_aeval_elim, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      field3 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h8 P
  have h6 := n2.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_ (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2
        _ _ fun i hi =>
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (?_ : N + i * N ≤ N + N * N)
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2
              (n2.2 i) _) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
      (by nlinarith) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 hdl _)
  · rw [h8]
    exact hD
  · rw [h8, fn94]
    unfold field8
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← field_eq_aeval_elim]

end Model

end NSAddPowLe

end ExplicitBounds2.NS393.NSFieldAlgebraMv
