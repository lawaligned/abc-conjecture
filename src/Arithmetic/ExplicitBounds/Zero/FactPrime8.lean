import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial CoreLib.JetTheory.Jet

variable {p : ℕ} {m : ℕ}

private lemma zero_lt_pow5 [Fact p.Prime] {σ : Type} (v : VarT fun _ : σ => m + 1) :
    0 < pow4 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma pred95 {σ S : Type} [CommRing S] {a b : ℕ} {P : Alg S fun _ : σ => m + 1}
    (h : Pred43 p m a P) (hb : b ≤ a) : Pred43 p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma pred_add4 {σ S : Type} [CommRing S] {a : ℕ} {P R : Alg S fun _ : σ => m + 1}
    (hP : Pred43 p m a P) (hR : Pred43 p m a R) : Pred43 p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma pred_sum_mem {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → Alg S fun _ : σ => m + 1) (h : ∀ i ∈ s, Pred43 p m a (P i)) :
    Pred43 p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact pred_add4 (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma pred_add_mul2 {σ S : Type} [CommRing S] {a b : ℕ} {P R : Alg S fun _ : σ => m + 1}
    (hP : Pred43 p m a P) (hR : Pred43 p m b R) : Pred43 p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma pred_weight_eq_gt {σ S : Type} [CommRing S] (d : Mon fun _ : σ => m + 1) (r : S) :
    Pred43 p m (Finsupp.weight (fun v => pow4 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma eq_zero115 {σ S : Type} [CommRing S] {w : ℕ} {P : Alg S fun _ : σ => m + 1}
    (h : Pred43 p m (w + 1) P) : eq7 p m w P = 0 := by
  ext d
  simp only [eq7, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma pred_one [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : Alg S fun _ : σ => m + 1} (h : constantCoeff P = 0) : Pred43 p m 1 P := by
  classical
  intro d hd
  have h6 : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.1 h6
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 fn94
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • pow4 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero fn94 (zero_lt_pow5 v).ne')

private lemma constantCoeff_eq_zero {σ S : Type} [CommRing S] {P : Alg S fun _ : σ => m + 1}
    (h : Pred43 p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma pred_rename {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (VarT fun _ : σ => m + 1) → VarT fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : Alg S fun _ : σ => m + 1} (h : Pred43 p m a P) : Pred43 p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine pred_sum_mem _ _ fun d hd => ?_
  rw [rename_monomial]
  refine pred95 (pred_weight_eq_gt _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma mulSum_eq_sum_one_pow_one_mul {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : VarT fun _ : ι => m + 1) :
    mulSum p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : VarT fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma mulSum_alg_eq_gt_add_one_eq {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    mulSum p m J (C a : Alg S fun _ : ι => m + 1) = C a := by
  unfold mulSum
  rw [aeval_C, algebraMap_eq]

private lemma mulSum_mul_eq_sum {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : VarT fun _ : ι => m + 1) :
    mulSum p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : VarT fun _ : κ => m + 1)) := by
  rw [map_mul, mulSum_alg_eq_gt_add_one_eq, mulSum_eq_sum_one_pow_one_mul, Finset.mul_sum]
  rfl

private lemma mulSum_map_eq_mulSum2 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : Alg S fun _ : ι => m + 1) :
    (mulSum p m A P).map f = mulSum p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [mulSum_alg_eq_gt_add_one_eq, MvPolynomial.map_C, MvPolynomial.map_C, mulSum_alg_eq_gt_add_one_eq]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (mulSum_eq_sum_one_pow_one_mul A v)).trans ?_).trans
      (congrArg (mulSum p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [mulSum_eq_sum_one_pow_one_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma mulSum_eq_mulSum_eq_gt_sum_mul [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : Alg S fun _ : ι => m + 1) :
    mulSum p m B (mulSum p m A P) = mulSum p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, mulSum_eq_sum_one_pow_one_mul, mulSum_eq_sum_one_pow_one_mul, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    mulSum_mul_eq_sum B _ (⟨(k, v.1.2), v.2⟩ : VarT fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def inrOneDef {σ τ : Type} (v : VarT fun _ : τ => m + 1) : VarT fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def fn86 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma varT_add [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (eqGtEq4 : FactPrimeCommRingCharPFintype) {x : WittPt p ι S} {A B : ι → κ → S}
    {y y' : WittPt p ι (Alg S fun _ : κ => m + 1)} (hy : VarTEqGt p m x A y) (hy' : VarTEqGt p m 0 B y') :
    VarTEqGt p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : VarTEqGt p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : mulSum p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : VarT fun _ : ι ⊕ ι => m + 1)) =
          mulSum p m A (X (⟨(l, j), h⟩ : VarT fun _ : ι => m + 1)) :=
        (mulSum_eq_sum_one_pow_one_mul _ _).trans (mulSum_eq_sum_one_pow_one_mul A ⟨(l, j), h⟩).symm
      change Pred43 _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : mulSum p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : VarT fun _ : ι ⊕ ι => m + 1)) =
          mulSum p m B (X (⟨(l, j), h⟩ : VarT fun _ : ι => m + 1)) :=
        (mulSum_eq_sum_one_pow_one_mul _ _).trans (mulSum_eq_sum_one_pow_one_mul B ⟨(l, j), h⟩).symm
      change Pred43 _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (eqGtEq4 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma varT_eq_gt_zero [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (eqGtEq4 : FactPrimeCommRingCharPFintype) (x : WittPt p ι S) :
    VarTEqGt p m x (fun _ _ => (0 : S)) (WittPt.map C x : WittPt p ι (Alg S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (eqGtEq4 p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [WittPt.map]

private lemma varT_zero_wittPt_eq [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (eqGtEq4 : FactPrimeCommRingCharPFintype) :
    VarTEqGt p m (0 : WittPt p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => genPt p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (eqGtEq4 p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def renameInrOneEq (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (Alg Ω fun _ : κ => m + 1) →ₐ[K] Alg Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (inrOneDef (σ := ι) (m := m))).restrictScalars K

private lemma varT_eq_gt_elim_zero_eq [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : WittPt p ι Ω} {J : ι → κ → Ω}
    {x' : WittPt p ι (Alg Ω fun _ : κ => m + 1)}
    (h : VarTEqGt p m x J x') :
    VarTEqGt p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (WittPt.map ((renameInrOneEq (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (Alg Ω fun _ : κ => m + 1) →+* Alg Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (renameInrOneEq (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have h6 : ∀ w : VarT fun _ : κ => m + 1, φ (X w) = X (inrOneDef w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (Alg Ω fun _ : κ => m + 1) →+* Alg Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (Alg Ω fun _ : κ => m + 1) →+* Alg Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : mulSum p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (mulSum p m J (X v)) := by
    refine (mulSum_eq_sum_one_pow_one_mul _ _).trans (Eq.trans ?_ (congrArg φ (mulSum_eq_sum_one_pow_one_mul J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : VarT fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (h6 _))).symm
  change Pred43 p m _ ((WittVector.map (φ : (Alg Ω fun _ : κ => m + 1) →+* Alg Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    mulSum p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact pred_rename (inrOneDef (σ := ι)) (fun _ => rfl) (h v)

private lemma constantCoeff_eq4 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : WittPt p ι Ω} {J : ι → κ → Ω} {x' : WittPt p ι (Alg Ω fun _ : κ => m + 1)}
    (h : VarTEqGt p m x J x') (g : NSEq.AlgEqGt K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (Alg Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (Alg Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have h6 : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (eq_map_ringHom φ x' g).trans
    (congrArg (fun e : NSEq.AlgEqGt K (m + 1) ι →ₐ[K] Ω => e g) (eq152 fun l => ?_))
  have hz : ∀ v : VarT fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constantCoeff_eq_zero (pred95 (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [mulSum_eq_sum_one_pow_one_mul, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (h6 _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [WittPt.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma eq_gt_genPt_eq {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : NSEq.AlgEqGt K (m + 1) ι) :
    ev K _ (fun l => genPt p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : VarT fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : VarT fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, eq_one_coeff_one]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : VarT fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : VarT fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma map_ringHom_eq [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : WittPt p ι Ω) (g : NSEq.AlgEqGt K (m + 1) ι) :
    ev K _ (WittPt.map (C : Ω →+* Alg Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (eq_map_ringHom (IsScalarTower.toAlgHom K Ω (Alg Ω fun _ : σ => m + 1)) x g).symm

private lemma shift_coeff_eq [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : WittPt p ι Ω) (Q : NSEq.AlgEqGt K (m + 1) ι) (I : Mon fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : Mon fun _ : ι => m + 1,
      ev K _ (genPt p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (eq_gt_genPt_eq (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [mul_mul _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [map_ringHom_eq, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [eq_field_dep_coeff, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma pred_weight_eq_gt_pow_one_eq {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : Mon fun _ : ι => m + 1) :
    Pred43 p m (Finsupp.weight (fun v => pow4 p m v.1.2) I)
      (ev K _ (fun l => genPt p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [eq_gt_genPt_eq, MvPolynomial.map_monomial, map_one]
  exact pred_rename (p := p) (S := Ω)
    (fun v : VarT fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : VarT fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (pred_weight_eq_gt (p := p) I (1 : Ω))

private lemma mulSum_shift_eq_mulSum [Fact p.Prime] (eqGtEq4 : FactPrimeCommRingCharPFintype) (f3 : FactPrimeField26) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : NSEq.AlgEqGt K (m + 1) ι) (x : WittPt p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : Pred43 p m w (shift p m x Q)) (hS : ExistsVarTAnd p m K x J) :
    mulSum p m (fn86 J) (eq7 p m w (shift p m x Q)) =
      mulSum p m (fn86 (0 : ι → κ → Ω)) (eq7 p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', x2, x3⟩ := hS (w + 1)
  let η : WittPt p ι (Alg Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => genPt p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (renameInrOneEq (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : WittPt p ι (Alg Ω fun _ : ι ⊕ κ => m + 1) :=
    WittPt.map (φ : (Alg Ω fun _ : κ => m + 1) →+* Alg Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := varT_zero_wittPt_eq (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) eqGtEq4
  have h1 : VarTEqGt p m x (fn86 J) (xs + η) := by
    have tendstoAtTop : fn86 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [fn86]
    rw [tendstoAtTop]
    exact varT_add eqGtEq4 (varT_eq_gt_elim_zero_eq K x2) hη
  have h0 : VarTEqGt p m x (fn86 0) (WittPt.map C x + η) := by
    have tendstoAtTop : fn86 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [fn86]
    rw [tendstoAtTop]
    exact varT_add eqGtEq4 (varT_eq_gt_zero (κ := ι ⊕ κ) eqGtEq4 x) hη
  rw [← (f3 p m K Ω ι (ι ⊕ κ) Q x (fn86 J) (xs + η) w hA h1).2,
    ← (f3 p m K Ω ι (ι ⊕ κ) Q x (fn86 0) (WittPt.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : Alg Ω fun _ : ι ⊕ κ => m + 1,
      eq7 p m w a - eq7 p m w b = eq7 p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine eq_zero115 ?_
  rw [mul_mul xs η Q (Finset.Subset.refl _), mul_mul (WittPt.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine pred_sum_mem _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := pred_weight_eq_gt_pow_one_eq (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : NSEq.AlgEqGt K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) :=
      fun g => (eq_map_ringHom φ x' g).symm
  rw [hxs, map_ringHom_eq]
  by_cases hI : Finsupp.weight (fun v => pow4 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← shift_coeff_eq]
      by_contra h6
      have := hA I (MvPolynomial.mem_support_iff.2 h6)
      omega
    rw [hc, map_zero, sub_zero]
    exact pred95 (pred_add_mul2 (pred_rename (inrOneDef (σ := ι)) (fun _ => rfl) (x3 _ hc)) hM)
      (by omega)
  · have p3 : Pred43 p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine pred_one ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeff_eq4 x2, sub_self]
    exact pred95 (pred_add_mul2 p3 hM) (by omega)

theorem factPrime22 : FactPrimeImpFactPrime14 := by
  intro eqGtEq4 f3 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := mulSum_shift_eq_mulSum eqGtEq4 f3 Q x J w hA hS
  set P := eq7 p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      mulSum p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        mulSum p m (Sum.elim ν b) ((mulSum p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [mulSum_map_eq_mulSum2, mulSum_eq_mulSum_eq_gt_sum_mul]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (fn86 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [fn86, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (fn86 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [fn86, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc mulSum p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = mulSum p m (Sum.elim ν b) ((mulSum p m (fn86 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = mulSum p m (Sum.elim ν b) ((mulSum p m (fn86 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = mulSum p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end ExplicitBounds2.NS393.Zero4
