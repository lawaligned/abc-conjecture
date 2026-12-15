import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial CoreLib.JetTheory.Jet

variable {p : ℕ} {m : ℕ}

section Pred43

private lemma pred_zero_alg_eq_gt_add_one {ι S : Type} [CommRing S] (w : ℕ) :
    Pred43 p m w (0 : Alg S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma pred95 {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : Alg S fun _ : ι => m + 1} (hP : Pred43 p m w P) : Pred43 p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma pred_add4 {ι S : Type} [CommRing S] {w : ℕ} {P Q : Alg S fun _ : ι => m + 1}
    (hP : Pred43 p m w P) (hQ : Pred43 p m w Q) : Pred43 p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma pred_sub3 {ι S : Type} [CommRing S] {w : ℕ} {P : Alg S fun _ : ι => m + 1}
    (hP : Pred43 p m w P) : Pred43 p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma pred_sub4 {ι S : Type} [CommRing S] {w : ℕ} {P Q : Alg S fun _ : ι => m + 1}
    (hP : Pred43 p m w P) (hQ : Pred43 p m w Q) : Pred43 p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact pred_add4 hP (pred_sub3 hQ)

private lemma pred_add_mul2 {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : Alg S fun _ : ι => m + 1}
    (hP : Pred43 p m w P) (hQ : Pred43 p m w' Q) : Pred43 p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma pred_mul3 {ι S : Type} [CommRing S] {w : ℕ} (P : Alg S fun _ : ι => m + 1)
    {Q : Alg S fun _ : ι => m + 1} (hQ : Pred43 p m w Q) : Pred43 p m w (P * Q) := by
  simpa using pred_add_mul2 (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma pred_sum_mem {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → Alg S fun _ : ι => m + 1) (h : ∀ k ∈ s, Pred43 p m w (f k)) :
    Pred43 p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Pred43 p m w) (fun _ _ => pred_add4) (pred_zero_alg_eq_gt_add_one w) h

private lemma pred_mul_pow3 {ι S : Type} [CommRing S] {w : ℕ} {P : Alg S fun _ : ι => m + 1}
    (hP : Pred43 p m w P) (k : ℕ) : Pred43 p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact pred_add_mul2 ih hP

private lemma pred_sum_mem_prod_mem {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → Alg S fun _ : ι => m + 1) (h : ∀ k ∈ s, Pred43 p m (w k) (f k)) :
    Pred43 p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact pred_add_mul2 (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma weight_eq_sum_mul {ι : Type} (a : VarT (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => pow4 p m v.1.2) a =
      ∑ v ∈ a.support, a v * pow4 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma zero_lt_pow5 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < pow4 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma pred_pow_one_alg_eq_gt_add {ι S : Type} [CommRing S] (v : VarT fun _ : ι => m + 1) :
    Pred43 p m (pow4 p m v.1.2) (X v : Alg S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [weight_eq_sum_mul]

private lemma pred_one8 [Fact p.Prime] {ι S : Type} [CommRing S] {P : Alg S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : Pred43 p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr fn94
  rw [weight_eq_sum_mul]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * pow4 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero fn94 (zero_lt_pow5 v.2).ne')

private lemma pred_pow_one_mulSum {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : VarT fun _ : ι => m + 1) : Pred43 p m (pow4 p m v.1.2) (mulSum p m J (X v)) := by
  rw [mulSum, aeval_X]
  exact pred_sum_mem _ _ fun k _ => pred_mul3 _ (pred_pow_one_alg_eq_gt_add (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma pred_add_eval₂ {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* Alg S fun _ : ι => m + 1) (g : VarT (fun _ : κ₁ => m + 1) → Alg S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, Pred43 p m (pow4 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : Alg A fun _ : κ₁ => m + 1} (hP : Pred43 p m w P) : Pred43 p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine pred_sum_mem _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine pred_mul3 _ ?_
  have h8 := hP d hd
  have h9 : d ≠ 0 := by rintro rfl; simp at h8; omega
  obtain ⟨v0, x2⟩ := Finsupp.support_nonempty_iff.mpr h9
  rw [Finsupp.prod]
  refine pred95 ?_ (pred_sum_mem_prod_mem d.support (fun v => d v * (pow4 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => pred_mul_pow3 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp x2)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) x2)
  rw [weight_eq_sum_mul] at h8
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end Pred43

section Witt
variable [Fact p.Prime]

private lemma truncate_add_one_eq_truncate_add_one {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma coeff_eq_coeff6 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma sub_coeff_eq_coeff2 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeff_eq_coeff6
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    truncate_add_one_eq_truncate_add_one fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma genPt_one_coeff_one_eq {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (genPt p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [genPt, WittVector.coeff_mk, show j ≤ m by omega]

private lemma eval_coeff_zero_eq_constantCoeff_eval {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma constantCoeff_eq_zero {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : Alg S fun _ : ι => m + 1} (h : Pred43 p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma pred_pow_add_one2 (eqGtEq4 : FactPrimeCommRingCharPFintype) {κ : Type} (s : ℕ)
    (a b : WittVector p (Alg Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, Pred43 p m (pow4 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, Pred43 p m (pow4 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    Pred43 p m (pow4 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := eqGtEq4 p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* Alg Ω fun _ : Fin 2 => m + 1)
      ((0 : WittPt p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * genPt p (fun _ : Fin 2 => m + 1) Ω k) =
      genPt p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : Pred43 p m (pow4 p m j + 1)
      ((eval₂ (WittVector.map C) (genPt p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : WittPt p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        mulSum p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : WittPt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : Pred43 p m (pow4 p m j + 1)
      ((genPt p (fun _ : Fin 2 => m + 1) Ω 0 + genPt p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : WittPt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [mulSum]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : VarT (fun _ : Fin 2 => m + 1) → Alg Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, Pred43 p m (pow4 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := pred_add_eval₂ C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (Alg Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (genPt p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply truncate_add_one_eq_truncate_add_one
    intro i hi
    rw [WittVector.map_coeff, genPt_one_coeff_one_eq k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((genPt p (fun _ : Fin 2 => m + 1) Ω 0 +
      genPt p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeff_eq_coeff6
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma constantCoeff_eval_map_coeff {ι κ : Type} (x : WittPt p ι Ω)
    (x' : WittPt p ι (Alg Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [eval_coeff_zero_eq_constantCoeff_eval, eval_coeff_zero_eq_constantCoeff_eval, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma constantCoeff_coeff_zero_eq {ι κ : Type} [Fintype κ] {x : WittPt p ι Ω} {J : ι → κ → Ω}
    {x' : WittPt p ι (Alg Ω fun _ : κ => m + 1)} (h : VarTEqGt p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : Pred43 p m (pow4 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - mulSum p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constantCoeff_eq_zero (by omega) h0
  have e1 := constantCoeff_eq_zero (zero_lt_pow5 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (pred_pow_one_mulSum (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma mem_imp_eq_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v fn94
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun fn94 i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma varT_and_not_mem_le (eqGtEq4 : FactPrimeCommRingCharPFintype) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : WittPt p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, NSEq.LtCoeffEq (m + 1) (eval x (ρ i)) 0)
    (tendstoAtTop : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : WittPt p ι (Alg Ω fun _ : κ => m + 1), VarTEqGt p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      Pred43 p m (pow4 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := eqGtEq4 p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : Pred43 p m (pow4 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        mulSum p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h8 : mulSum p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [mulSum]
    refine (aeval_X _ _).trans ?_
    simp [tendstoAtTop i hi, zero_pow hp0]
  rw [h8, sub_zero, sub_coeff_eq_coeff2] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma varT_and_not_mem_le_pred_pow_add (eqGtEq4 : FactPrimeCommRingCharPFintype) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : WittPt p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (h6 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : WittPt p ι (Alg Ω fun _ : κ => m + 1)) (hx' : VarTEqGt p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      Pred43 p m (pow4 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : WittPt p ι (Alg Ω fun _ : κ => m + 1), VarTEqGt p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      Pred43 p m (pow4 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (Alg Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with h8
  have h9 : ∀ i ∉ T, ∀ j ≤ m, Pred43 p m (pow4 p m j + s) ((E i).coeff j) := hE
  set c : VarT (fun _ : ι => m + 1) → Alg Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have h10 : ∀ v, Pred43 p m (pow4 p m v.1.2 + s) (c v) := by
    intro v
    have fn94 : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact pred_zero_alg_eq_gt_add_one _
    · exact pred_sub3 (h9 _ h _ (by omega))
  have h11 : ∀ k j (hj1 : j < m + 1), Pred43 p m (pow4 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => h10 _
  set σ : (Alg (Alg Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* Alg Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have h14 : ∀ {w : ℕ} (_ : 0 < w) {P : Alg (Alg Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      Pred43 p m w P → Pred43 p m (w + s) (σ P) :=
    fun hw _ hP => pred_add_eval₂ (RingHom.id _) c s h10 hw hP
  have h15 : ∀ y : WittVector p (Alg Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have h16 : ∀ (K : ι → ι → Alg Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (mulSum p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [mulSum]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → Alg Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set x2 : ι → MvPolynomial ι (WittVector p (Alg Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with h17
  obtain ⟨h3, hY⟩ := eqGtEq4 p m (Alg Ω fun _ : κ => m + 1) ι ι x' J'
  set mulAddC₀'PowLe : WittPt p ι (Alg (Alg Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      genPt p (fun _ : ι => m + 1) (Alg Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → Alg Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (x2 i))).coeff 0 * J' l k with hG
  have hY' : VarTEqGt p m (fun i => eval x' (x2 i)) G
      (fun i => eval₂ (WittVector.map C) mulAddC₀'PowLe (x2 i)) := hY mulAddC₀'PowLe h3 ι x2
  have hx0 := constantCoeff_coeff_zero_eq hx'
  refine ⟨fun l => WittVector.map σ (mulAddC₀'PowLe l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        Pred43 p m (pow4 p m j + s) ((WittVector.map σ (mulAddC₀'PowLe l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : Pred43 p m (pow4 p m j + 1)
          ((mulAddC₀'PowLe l - WittVector.map C (x' l)).coeff j - mulSum p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (mulAddC₀'PowLe l) - x' l).coeff j =
          σ ((mulAddC₀'PowLe l - WittVector.map C (x' l)).coeff j - mulSum p m J' (X ⟨(l, j), hj1⟩)) +
            σ (mulSum p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, h15]
      rw [e1, h16]
      refine pred_add4 (pred95 (by omega) (h14 (by omega) h)) ?_
      exact pred_sum_mem _ _ fun k _ => pred_mul3 _ (h11 _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have h18 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change Pred43 p m (pow4 p m j + 1)
      ((WittVector.map σ (mulAddC₀'PowLe l) - WittVector.map C (x l)).coeff j -
        mulSum p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, Pred43 p m (pow4 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : Pred43 p m (pow4 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - mulSum p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : Pred43 p m (pow4 p m j) (mulSum p m J (X ⟨(l, j), hj2⟩)) := pred_pow_one_mulSum J _
      simpa using pred_add4 (pred95 (by omega) h) h'
    have hsum := pred_pow_add_one2 eqGtEq4 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (mulAddC₀'PowLe l) - x' l) ha (fun j hj => pred95 (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (mulAddC₀'PowLe l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (mulAddC₀'PowLe l) - x' l) := by ring
    have h : Pred43 p m (pow4 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - mulSum p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have x3 : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (mulAddC₀'PowLe l) - x' l)).coeff j -
        mulSum p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (mulAddC₀'PowLe l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (mulAddC₀'PowLe l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - mulSum p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (mulAddC₀'PowLe l) - x' l).coeff j := by ring
    rw [x3]
    exact pred_add4 (pred_add4 (by simpa using hsum) h) (pred95 (by omega) (hδ l j hj))
  ·
    intro i hi
    have x4 : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* Alg Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have h19 : eval₂ (WittVector.map C) (fun l => WittVector.map σ (mulAddC₀'PowLe l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) mulAddC₀'PowLe (x2 i)) := by
      rw [eval₂_comp_left, h17]
      simp only
      rw [eval₂_map, x4]
      rfl
    set Y := eval₂ (WittVector.map C) mulAddC₀'PowLe (x2 i) with x5
    have h20 : eval x' (x2 i) = E i := by simp only [h17, h8]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (x2 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [h17]
        rw [pderiv_map]
        exact constantCoeff_eval_map_coeff x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, h6 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), Pred43 p m (pow4 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : Pred43 p m (pow4 p m j + 1)
          ((Y - WittVector.map C (eval x' (x2 i))).coeff j - mulSum p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [h20] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - mulSum p m G (X ⟨(i, j), hj1⟩)) +
            σ (mulSum p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, h15]
      have h22 : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have x6 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases h24 : k ∈ T
          · simp [h24, hc]
          · simp [h24, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have p3 : Pred43 p m (pow4 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine pred_sum_mem _ _ fun k _ => ?_
        have hn : Pred43 p m 1 (G i k - C (constantCoeff (G i k))) := pred_one8 (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have p4 : Pred43 p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact pred_mul3 _ hn
        exact pred95 (by omega) (pred_add_mul2 p4 (h11 k j hj1))
      have x3 : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← x6, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [h22, add_mul]
      rw [e1, h16, x3]
      have hQ := pred95
        (show pow4 p m j + (s + 1) ≤ pow4 p m j + 1 + s by omega) (h14 (by omega) h)
      convert pred_add4 hQ p3 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have h25 : ∀ j ≤ m, Pred43 p m (pow4 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := pred_sub4 (pred95 (by omega) (hd j (by omega))) (h9 i hi j hj)
      simpa using this
    have x7 := pred_pow_add_one2 eqGtEq4 s (E i) (WittVector.map σ Y - E i) (h9 i hi) h25 j hj
    rw [h19]
    have h26 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [h26]
    convert pred_add4 (pred95 (by omega) x7) (hd j hj1) using 1
    ring

end Step

theorem factPrime48 : FactPrimeImpFactPrimeDefEq := by
  intro eqGtEq4 p _ m t Ω ι κ _ _ _ _ T ρ x J hz h8 tendstoAtTop
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, eval_coeff_zero_eq_constantCoeff_eval, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, h6, hM⟩ := mem_imp_eq_zero T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v x2 fn94 => h8.2 v x2 fun i hi => by simpa only [hD] using fn94 i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : WittPt p ι (Alg Ω fun _ : κ => m + 1), VarTEqGt p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, Pred43 p m (pow4 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact varT_and_not_mem_le eqGtEq4 T ρ x J hz tendstoAtTop
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact varT_and_not_mem_le_pred_pow_add eqGtEq4 T ρ x J M h6 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => pred95 (by omega) (h2 i hi j hj)⟩

end ExplicitBounds2.NS393.Zero4
