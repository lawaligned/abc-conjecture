import Arithmetic.ExplicitBounds.NSAlgAlgEq.LtCoeffIffTruncateEq
import Arithmetic.ExplicitBounds.NSAlgAlgEq.EqNoneCoeffZero

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open NSEq (AlgEqGt FactPrimeField)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem weight_eq_gt_mul2 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem weight_pow_le_mul {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mon fun _ : ι => n}
    {c : ℕ} (h : wdeg p 1 a ≤ c) : Finsupp.weight (pow4 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (wdeg_one_le_iff_pow_le hn a c).1 h

theorem wdeg_one_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mon fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (pow4 p) a ≤ c * (p : ℤ) ^ (n - 1)) : wdeg p 1 a ≤ c :=
  (wdeg_one_le_iff_pow_le hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev AlgAlgEqFin : Type := Alg (AlgEqGt K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev eqCarrierEqGtSubPow : NSAux32.RFiltration (AlgAlgEqFin K s n) :=
  NSAux32.eqCarrierEqAbsMem _ fun v => -pow4 p v

variable (p s n) in
private def oneEqNone (v : VarT fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else pow4 p v

variable (p K s n) in
private abbrev eqEqEqCarrierPow : NSAux32.RFiltration (AlgAlgEqFin K s n) :=
  eqEq2 (NSAux32.eqCarrierEqAbsMem K (pow4 p)) (-Finsupp.weight (oneEqNone p s n))

variable (K s) in
def aevalOne : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem sub_le_weight_pow {f : AlgAlgEqFin K s n} {x : ℤ}
    (hf : f ∈ (eqCarrierEqGtSubPow p K s n).F x) {a : Mon fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (pow4 p) a := by
  have h := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hf a ha
  have := weight_eq_gt_mul2 (-1) (pow4 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem algebraMap_algAlg_mem_eqCarrier (c : K) :
    algebraMap K (AlgAlgEqFin K s n) c ∈ (eqCarrierEqGtSubPow p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact NSAux32.mem_eqCarrier_zero3 _ _

private theorem algebraMap_algAlg_mem_eqEq (c : K) :
    algebraMap K (AlgAlgEqFin K s n) c ∈ (eqEqEqCarrierPow p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact mem_eqEq2 _ (NSAux32.mem_eqCarrier_zero3 _ _)

private theorem zero_le_weight_oneEq (a : Mon fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (oneEqNone p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold oneEqNone pow4
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def elimOneGenPt : WittPt p (Option (Fin s)) (AlgEqGt K n (Fin s)) :=
    fun o => o.elim 1 (genPt p _ K)

omit [Fact p.Prime] in
private theorem mem_eqCarrier_zero (f : AlgAlgEqFin K s n) :
    f ∈ (eqCarrierEqGtSubPow p K s n).F 0 := by
  refine NSAux32.mem_eqCarrier_iff_mem_support_weight_le.2 fun a _ => ?_
  have := weight_eq_gt_mul2 (-1) (pow4 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [zero_le_weight_pow (p := p) a]

omit [Fact p.Prime] in
private theorem leCoeff_eqCarrier_sub_one_genPt_algEq_fin (o : Option (Fin s)) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) (-1) m (genPt p _ (AlgEqGt K n (Fin s)) o) :=
  leCoeff6 _ o m fun v _ => by
    rw [neg_one_mul]
    exact NSAux32.mem_eqCarrier _ v

omit [Fact p.Prime] in
private theorem leCoeff_eqEq_zero_genPt (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 0 m (genPt p _ (AlgEqGt K n (Fin s)) none) :=
  leCoeff6 _ none m fun v fn94 => mem_eqEq v (by simp [Finsupp.weight_single, oneEqNone, fn94])

omit [Fact p.Prime] in
private theorem leCoeff_eqEq_one_genPt_algEq_fin_some (l : Fin s) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 1 m (genPt p _ (AlgEqGt K n (Fin s)) (some l)) :=
  leCoeff6 _ (some l) m fun v fn94 => mem_eqEq v
    (by simp [Finsupp.weight_single, oneEqNone, fn94, pow4])

private theorem leCoeff_zero_map_ringHom (w : WittVector p (AlgEqGt K n (Fin s))) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) 0 m
      (WittVector.map (C : AlgEqGt K n (Fin s) →+* AlgAlgEqFin K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact NSAux32.mem_eqCarrier_zero3 _ _

private theorem leCoeff_eqEq_one_map (l : Fin s) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 1 m
      (WittVector.map (C : AlgEqGt K n (Fin s) →+* AlgAlgEqFin K s n) (genPt p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine mem_eqEq2 _ ?_
  by_cases hj : j < n
  · have hc : (genPt p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [genPt, hj]
    rw [hc]
    exact NSAux32.mem_eqCarrier (pow4 p) _
  · have hc : (genPt p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [genPt, hj]
    rw [hc]
    exact zero_mem _

theorem elimOne_mem_wtLE_one (hn : 0 < n) {A : AlgEqGt K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ wtLE p _ K 1 c) : ev K _ (elimOneGenPt p K s n) A ∈ wtLE p _ K 1 c := by
  refine mem_wtLE_one hn ?_ le_rfl
  unfold ev
  refine NSAux32.RFiltration.aeval_mem3 _ (NSAux32.monotone_eqCarrier4 _) (fun a => ?_) (pow4 p) _ _ A (fun v _ => ?_)
    fun a ha => weight_pow_le_mul hn (mem_wtLE_dep_iff.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact NSAux32.mem_eqCarrier_zero3 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (AlgEqGt K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact NSAux32.monotone_eqCarrier4 _ (by simp [pow4]) (NSAux32.eqCarrierEqAbsMem K (pow4 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (genPt p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (genPt p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [genPt, hj]
      rw [hc]
      exact NSAux32.mem_eqCarrier (pow4 p) _

theorem elimOne_inclOf_option_fin (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (elimOneGenPt p K s n) (inclOf p (fun _ : Option (Fin s) => n) K f) =
      inclOf p (fun _ : Fin s => n) K (aevalOne K s f) := by
  have h : (ev K _ (elimOneGenPt p K s n)).comp (inclOf p (fun _ : Option (Fin s) => n) K) =
      (inclOf p (fun _ : Fin s => n) K).comp (aevalOne K s) := by
    refine algHom_ext fun o => ?_
    have fn94 : (genPt p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (AuxPoly.bot_bot (fun _ => hn) o) :=
      AuxPoly.genPt_one_coeff_one_eq (p := p) (A := K) (AuxPoly.bot_bot (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclOf, aeval_X, map_pow, fn94, eq_one_coeff_one]
    cases o <;> simp [AuxPoly.bot_bot, elimOneGenPt, aevalOne, inclOf]
  exact DFunLike.congr_fun h f

private theorem aevalOne_eq_aeval_one (f : MvPolynomial (Option (Fin s)) K) :
    aevalOne K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : aevalOne K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [aevalOne, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem aevalOne_coeff_eq (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (aevalOne K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [aevalOne_eq_aeval_one, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem weight_one_optionElim_eq (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem aevalOne_ne_zero {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : aevalOne K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (aevalOne K s f).coeff a.some = 0 := by simp [hz]
  rw [aevalOne_coeff_eq, Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra h6
    have h1 := hf h6
    have h2 := hf ha
    rw [← hae, weight_one_optionElim_eq] at h2
    rw [weight_one_optionElim_eq] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem aevalOne_totalDegree_le {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (aevalOne K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (aevalOne_coeff_eq f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [weight_one_optionElim_eq] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem weight_pow_le_weight {k : ℕ} {Q : AlgEqGt K n (Fin s)}
    {Qs : AlgEqGt K n (Option (Fin s))}
    (h8 : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittPt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : Mon fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (Mon fun _ : Fin s => n))
      (c : (Mon fun _ : Fin s => n) → AlgEqGt K n (Fin s)),
      ev K _ (elimOneGenPt p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (pow4 p) J ≤ Finsupp.weight (pow4 p) I ∧
        c J ∈ (NSAux32.eqCarrierEqAbsMem K (pow4 p)).F (Finsupp.weight (pow4 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (pow4 p) I < M + 1 :=
    ⟨(Finsupp.weight (pow4 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : WittPt p (Option (Fin s)) (AlgAlgEqFin K s n), e = genPt p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : WittPt p (Fin s) (AlgAlgEqFin K s n), z = WittPt.map C (genPt p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (AlgAlgEqFin K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (AlgAlgEqFin K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : WittPt p (Fin s) (AlgAlgEqFin K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, h9⟩ : ∃ pt : WittPt p (Option (Fin s)) (AlgAlgEqFin K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (eqCarrierEqGtSubPow p K s n).F := NSAux32.monotone_eqCarrier4 _
  have he1 (o) : NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) (-1) (n - 1) (e o) := he ▸ leCoeff_eqCarrier_sub_one_genPt_algEq_fin o _
  have h10 (j) : NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) 0 (n - 1) (z j) := hz ▸ leCoeff_zero_map_ringHom _ _
  have l2 : NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 0 (n - 1) (e none) := he ▸ leCoeff_eqEq_zero_genPt _
  have h11 (j) : NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ leCoeff_eqEq_one_genPt_algEq_fin_some j _
  have hzJ (j) : NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 1 (n - 1) (z j) := hz ▸ leCoeff_eqEq_one_map j _
  have hu1 : NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine NSAux32.LeCoeffMemMulPow.aux16 fun i _ => NSAux32.LeCoeffMemMulPow.mono m1 ((he1 none).sub6.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) 0 (n - 1) u := by
    have h := (NSAux32.LeCoeffMemMulPow.one_one (Φ := eqCarrierEqGtSubPow p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have l3 : NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 0 (n - 1) u := by
    rw [hu]
    exact NSAux32.LeCoeffMemMulPow.aux16 fun i _ => (l2.sub6.pow i).aux409 (mul_zero _)
  have hxJ : NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (NSAux32.LeCoeffMemMulPow.one_one (Φ := eqEqEqCarrierPow p K s n) (m := n - 1)).add l2
  have x2 (j) : NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((h10 j).mul hu1).aux409 (by norm_num)).add
      (((he1 (some j)).mul hu0).aux409 (by norm_num))
  have x3 (j) : NSAux32.LeCoeffMemMulPow (eqEqEqCarrierPow p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h11 j)).mul l3).aux409 (add_zero _)).add (hzJ j).sub6
  have h14 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : WittPt p (Option (Fin s)) (AlgAlgEqFin K s n),
      d = WittPt.map C (elimOneGenPt p K s n) + e - pt := ⟨_, rfl⟩
  have x4 (o) : NSAux32.LeCoeffMemMulPow (eqCarrierEqGtSubPow p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, h9, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, WittPt.map,
          elimOneGenPt, map_one]
        ring
      rw [h0]
      exact NSAux32.LeCoeffMemMulPow.trivObj
    | some j =>
      have h15 : WittPt.map C (elimOneGenPt p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, h9, Pi.sub_apply, Pi.add_apply, Option.elim_some, h15, hy]
        linear_combination (-(z j + e (some j))) * h14
      rw [h0]
      exact (((h10 j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).sub6.pow (M + 1))).aux409 (by push_cast; ring)
  have h1 : ev K _ (elimOneGenPt p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = WittPt.map C (elimOneGenPt p K s n) + e := by rw [hd]; abel
    rw [hs, he, map_ringHom_alg_add_genPt]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have h16 : ev K _ d (monomial (0 : Mon fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [mul_mul pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), zero_eq8,
      Module.End.one_apply, h16, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (field42 p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (eqCarrierEqGtSubPow p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J tendstoAtTop => ?_
      have hm := monomial_mem_mul _ m1 algebraMap_algAlg_mem_eqCarrier x4 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (pow4 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := one_le_weight_pow (p := p) (Finset.ne_of_mem_erase tendstoAtTop)
        nlinarith
      simpa using (eqCarrierEqGtSubPow p K s n).mul
        (mem_eqCarrier_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra h6
    have := sub_le_weight_pow hmem (mem_support_iff.2 h6)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (field42 p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [mul_mul z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, map_ringHom_eq, genPt_eq]
  refine ⟨(field42 p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, h9, h8, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have h17 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (eqEqEqCarrierPow p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (eqEqEqCarrierPow p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using NSAux32.RFiltration.pow _ (NSAux32.RFiltration.pow _ h0 (p ^ (n - 1))) (n * k)
    have x5 := monomial_mem_mul _ (monotone_eqEq2 (NSAux32.monotone_eqCarrier4 _) _)
      algebraMap_algAlg_mem_eqEq x3 J
    have x6 := monomial_mem_mul _ m1 algebraMap_algAlg_mem_eqCarrier x2 J
    have x7 := (eqEqEqCarrierPow p K s n).mul h17 x5
    have h18 := (eqCarrierEqGtSubPow p K s n).mul
      (mem_eqCarrier_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) x6
    refine ⟨by linarith [sub_le_weight_pow h18 (mem_support_iff.2 hc)], ?_⟩
    refine NSAux32.monotone_eqCarrier4 _ ?_ (mem_eqEq_iff_coeff.1 x7 I)
    have := zero_le_weight_oneEq (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem ne_zero_and_totalDegree (factPrime120 : FactPrimeField) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AlgEqGt K n (Fin s)), Q ≠ 0 →
        Q ∈ wtLE p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → Mon fun _ : Fin s => n) (A : Fin m → AlgEqGt K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          inclOf p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, wdeg p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ wtLE p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := ne_zero_and_isHomogeneous ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q x2 x3 => ?_⟩
  classical
  obtain ⟨Qs, x4, h8⟩ := fn121 factPrime120 p K (Fin s) n k Q hn x3
  have h9 : ev K _ (elimOneGenPt p K s n) Qs = Q := by
    have h := h8 (AlgEqGt K n (Fin s)) 1 (genPt p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, genPt_eq] at h
    exact h
  have h10 : Qs ≠ 0 := fun h => x2 (by rw [← h9, h, map_zero])
  obtain ⟨h, δ, oneAddListHeight2_2, hhom, h11, x5⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h10 x4 le_rfl
  have x6 := mem_span_abs_exists x4 (inclOf_dep_mem_wtEq (fun _ => hn) hhom) x5
  set G : Set (AlgEqGt K n (Fin s)) := {x | ∃ J : Mon fun _ : Fin s => n,
      wdeg p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ wtLE p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : Mon fun _ : Option (Fin s) => n)
      (hI : wdeg p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ wtLE p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (elimOneGenPt p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := weight_pow_le_mul (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, h14, hc⟩ := weight_pow_le_weight (k := k) h8 I
    rw [map_mul, h14, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h15 : c J = 0
    · simp [h15]
    obtain ⟨hJI, hcF⟩ := hc J h15
    have hA' : A ∈ wtLE p _ K 1 (κ : ℝ) :=
      mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hA a ha).trans (by exact_mod_cast h11)
    have h2 := mul_mem_wtLE_dep_add (mem_wtLE_one hn hcF (hJI.trans hw)) (elimOne_mem_wtLE_one hn hA')
    refine Submodule.subset_span ⟨J, (wdeg_one_le hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (elimOneGenPt p K s n) A,
      mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : inclOf p (fun _ : Fin s => n) K (aevalOne K s h) ∈ Submodule.span K G := by
    rw [← elimOne_inclOf_option_fin hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (elimOneGenPt p K s n)).toLinearMap)).2 ?_ x6
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J tendstoAtTop A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, aevalOne K s h, aevalOne_ne_zero hhom oneAddListHeight2_2,
    (aevalOne_totalDegree_le hhom).trans (h11.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨tendstoAtTop i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end ExplicitBounds2.NSAlgAlgEq
