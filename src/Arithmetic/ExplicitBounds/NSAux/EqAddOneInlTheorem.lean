import Arithmetic.ExplicitBounds.NSAux.EqInlSub
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.MonomialOneMemVanishAtDepIndWt
import Arithmetic.ExplicitBounds.NSAux.AbsInrLe

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.Jet.NSAevalSubZero (mem_wtLE_dep7 mem_wtLE_dep_indWt_mul_div_pow translate_dep_mem_wtGE_dep_indWt_mul mem_wtGT_dep
  indWt_univ_finset_eq_one zero_le_indWt)

section Sec97
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem leCoeff_sub2 {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {g : ℤ} {a b : WittVector p S}
    (ha : NSAux32.LeCoeffMemMulPow Φ g m a) (hb : NSAux32.LeCoeffMemMulPow Φ g m b) : NSAux32.LeCoeffMemMulPow Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.sub6

private theorem monomial_mem_mul_sum [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : NSAux32.RFiltration S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : WittPt p σ S} {g : ℤ} (hz : ∀ l, NSAux32.LeCoeffMemMulPow Φ g m (z l)) (I : Mon (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (pdeg p I l : ℤ)) :=
  dep_mem Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem mul_sum_pdeg_mul_div_pow_add [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : Mon (fun _ : σ => m + 1)) :
    ((g * ∑ l, (pdeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * wdeg p 1 I := by
  rw [wdeg_eq_sum_pdeg_div]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem aux459 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : WittPt p σ (Alg K dep)} {g : ℤ} (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p dep K (m + 1) T) g m (z l))
    (I : Mon (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ wtLE p dep K (indWt T) (g * wdeg p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← mul_sum_pdeg_mul_div_pow_add]
  exact mem_wtLE_dep_indWt_mul_div_pow hn (monomial_mem_mul_sum (Φ := eq59 p dep K (m + 1) T)
    (NSAux32.monotone_eqCarrier4 _) (fun c => NSAux32.mem_eqCarrier_zero3 _ c) hz I c)

theorem mem_wtLE_dep_indWt [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : WittPt p σ (Alg K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p dep K (m + 1) T) g m (z l)) {A : Alg K (fun _ : σ => m + 1)}
    (hA : A ∈ wtLE p _ K 1 γ) :
    ev K _ z A ∈ wtLE p dep K (indWt T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => mem_wtLE_dep7 (fun _ => le_rfl) ?_
    (aux459 hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hA a ha) (by exact_mod_cast hg)

theorem monomial_one_mem_vanishAt [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : WittPt p L K} {z : WittPt p σ (Alg K dep)}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT dep K (m + 1) T y) (-1) m (z l)) {I : Mon (fun _ : σ => m + 1)}
    (hI : γ < wdeg p 1 I) :
    ev K _ z (monomial I 1) ∈ vanishAt dep K y (indWt T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := monomial_mem_mul_sum (K := K) (Φ := eqEqCarrierVarT dep K (m + 1) T y)
    (fun _ _ hxy _ hP => NSAux32.monotone_eqCarrier4 _ hxy hP)
    (fun c => by
      change translate dep K y (algebraMap K _ c) ∈ (NSAux32.eqCarrierEqAbsMem K _).F 0
      rw [AlgHom.commutes]
      exact NSAux32.mem_eqCarrier_zero3 _ c) hz I 1
  rw [neg_mul] at h
  have h' := translate_dep_mem_wtGE_dep_indWt_mul hn h
  rw [mul_sum_pdeg_mul_div_pow_add, Int.cast_one, one_mul] at h'
  exact mem_wtGT_dep hI h'

end Sec97

private theorem mem_absAtom_foldrSup {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : TruncJets p dep (ModP.Fbar p) N}
    (x₀ : Term (Arithmetic2.Constraint L V)) (l : List (Term (Arithmetic2.Constraint L V)))
    (h0 : q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y x₀) (hl : ∀ w ∈ l, q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y w) :
    q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y (Term.foldrSupDef x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def eqAddOneInrInl (i : Fin s) : WittPt p ι (Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)) :=
  fun l => genPtAbsInrFbar (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def eqAddOneInlTheorem : WittPt p ι (Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)) :=
  fun l => genPtAbsInrFbar (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem eqAdd_eq_add_eqInl (i : Fin s) :
    eqAddOneInrInl (κ := κ) (φ := φ) (m := m) p i + eqInlSub (κ := κ) (φ := φ) (n := m + 1) p i =
      eqAddOneInlTheorem (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, eqAddOneInrInl, eqAddOneInlTheorem, eqInlSub]
  abel

theorem fbar_eq_gt_add_one_eqAdd_eq :
    ev (ModP.Fbar p) (fun _ : ι => m + 1) (eqAddOneInlTheorem (κ := κ) (φ := φ) (m := m) (s := s) p) =
      renameInlOneEq (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [eq_one_coeff_one, renameInlOneEq, rename_X]
  change (genPt p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [genPt, WittVector.coeff_mk,
    show v.1.2 < absInrInl ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem fbar_eq_gt_add (i : Fin s) :
    ev (ModP.Fbar p) (fun _ : ι => m + 1) (eqAddOneInrInl (κ := κ) (φ := φ) (m := m) p i) =
      renameInrInlEq (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [eq_one_coeff_one, renameInrInlEq, rename_X]
  change (genPt p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [genPt, WittVector.coeff_mk,
    show v.1.2 < absInrInl ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem leCoeff_absInr_add_one_fbar_add_one [Finite (Struct16 ι κ φ s)] (T : Finset (Struct16 ι κ φ s))
    (t : Struct16 ι κ φ s) (ht : absInrInl ι κ φ (m + 1) s t = m + 1) :
    NSAux32.LeCoeffMemMulPow (eq59 p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (genPtAbsInrFbar (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (Struct16 ι κ φ s)
  (leCoeff_dep_mem_pow T t m).aux409 (by rw [ht, Nat.sub_self, pow_zero])

theorem leCoeff_absInr_add_one [Finite (Struct16 ι κ φ s)] (T : Finset (Struct16 ι κ φ s))
    (i : Fin s) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (m + 1) T) 1 m
      (eqInlSub (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : absInrInl ι κ φ (m + 1) s t = m + 1) :=
    (leCoeff_absInr_add_one_fbar_add_one (p := p) T t ht).mono (NSAux32.monotone_eqCarrier4 _) (by split_ifs <;> norm_num)
  leCoeff_sub2 (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem leCoeff_absInr_add_one3 (i : Fin s) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (m + 1) Finset.univ) 1 m
      (eqAddOneInrInl (κ := κ) (φ := φ) (m := m) p i l) :=
  (leCoeff_absInr_add_one_fbar_add_one Finset.univ _ rfl).aux409 (by simp)

theorem leCoeff_absInr_add_one2 {i i' : Fin s} (hi : i' < i) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (m + 1) (filterEqGtAbsInr κ i'))
      0 m (eqAddOneInrInl (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : Struct16 ι κ φ s) ∉ filterEqGtAbsInr κ i' := by
    simp [filterEqGtAbsInr, not_le.2 hi]
  exact (leCoeff_absInr_add_one_fbar_add_one (filterEqGtAbsInr κ i') _ rfl).aux409 (by simp [h])

theorem leCoeff_eqEq_absInr_add (i : Fin s) (y : Struct16 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (m + 1) (filterEqGtAbsInr κ i)
      (intPt p _ y)) (-1) m (eqInlSub (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)
  set Φ := eqEqCarrierVarT (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (m + 1) (filterEqGtAbsInr κ i)
    (intPt p (ModP.Fbar p) y)
  have hmem (t : Struct16 ι κ φ s) (ht : t ∈ filterEqGtAbsInr κ i)
      (hd : absInrInl ι κ φ (m + 1) s t = m + 1) :
      NSAux32.LeCoeffMemMulPow Φ (-1) m (genPt p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) t - intPt p R y t) := by
    have h := leCoeff_eqEq_dep_mem (dep := absInrInl ι κ φ (m + 1) s) (K := ModP.Fbar p)
      (n := m + 1) (filterEqGtAbsInr κ i) (intPt p (ModP.Fbar p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, WittPt.map_intPt_eq_intPt] at h
    exact h
  have hE :
      NSAux32.LeCoeffMemMulPow Φ (-1) m (intPt p R y (.inl l) - intPt p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (intPt p R y (.inl l) - intPt p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, truncate_intPt_eq_truncate (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have h6 := hmem (.inl l) (by simp [filterEqGtAbsInr]) rfl
  have h8 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [filterEqGtAbsInr]) rfl
  have key : eqInlSub (κ := κ) (φ := φ) (n := m + 1) p i l =
      (genPt p _ (ModP.Fbar p) (.inl l) - intPt p R y (.inl l) -
        (genPt p _ (ModP.Fbar p) (.inr (.inr (.inr (.inl (i, l))))) -
          intPt p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (intPt p R y (.inl l) - intPt p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold eqInlSub genPtAbsInrFbar
    abel
  rw [key]
  exact (leCoeff_sub2 h6 h8).add hE

end points

theorem fintypeDecidable44 : FintypeDecidableImpFintypeCardLe := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A x2 x3 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have x4 := absInr_le (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set x5 := 2 * eqZeroOneMul k s * N
  set term : Mon (fun _ : ι => m + 1) → Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s) := fun J =>
    renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) *
      ev (ModP.Fbar p) (fun _ : ι => m + 1) (eqInlSub (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with arg18
  set S := (field42 p (fun _ : ι => m + 1) (ModP.Fbar p) C).support
  have h6 : renameInlOneEq (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← fbar_eq_gt_add_one_eqAdd_eq (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← eqAdd_eq_add_eqInl (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      mul_mul _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [fbar_eq_gt_add]
  have h8 (J : Mon (fun _ : ι => m + 1)) : term J ∈ wtLE p _ _ 1 x2 := by
    have hB := mem_wtLE_dep_indWt x4 zero_le_one (leCoeff_absInr_add_one3 (p := p) i) (mem_wtLE_dep_sub J hC)
    have hH := aux459 x4 (leCoeff_absInr_add_one (p := p) Finset.univ i) J 1
    rw [fbar_eq_gt_add, indWt_univ_finset_eq_one] at hB
    rw [indWt_univ_finset_eq_one] at hH
    exact mem_wtLE_dep7 (fun _ => le_rfl) (by simp) (mul_mem_wtLE_dep_add hB hH)
  have hoff (J : Mon (fun _ : ι => m + 1)) (tendstoAtTop : wdeg p 1 J ≤ x5) (i' : Fin s) (hi' : i' < i) :
      term J ∈ wtLE p _ _ (indWt (filterEqGtAbsInr κ i')) x5 := by
    have hB := mem_wtLE_dep_indWt x4 le_rfl (leCoeff_absInr_add_one2 (p := p) hi') (mem_wtLE_dep_sub J hC)
    have hH := aux459 x4 (leCoeff_absInr_add_one (p := p) (filterEqGtAbsInr κ i') i) J 1
    rw [fbar_eq_gt_add] at hB
    exact mem_wtLE_dep7 (fun _ => le_rfl) (by simpa using tendstoAtTop) (mul_mem_wtLE_dep_add hB hH)
  refine ⟨S.filter (fun J => wdeg p 1 J ≤ x5), fun J tendstoAtTop => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 tendstoAtTop).2
    exact ⟨hJ', h8 J, hoff J hJ'⟩
  have hsplit : renameInlOneEq (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => wdeg p 1 J ≤ x5), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ wdeg p 1 J ≤ x5), term J * A := by
    rw [h6, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => wdeg p 1 J ≤ x5)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have h9 (g : ι → Fin (cardFin ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ wdeg p 1 J ≤ x5), term J * A ∈
        vanishAt (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) (intPt p _ (y' (.inr (.inr (i, g)))))
          (indWt (filterEqGtAbsInr κ i)) x5 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [absEqZero, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J tendstoAtTop => ?_
    have hI := monomial_one_mem_vanishAt x4 (leCoeff_eqEq_absInr_add (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 tendstoAtTop).2)
    have e : term J * A = ev (ModP.Fbar p) (fun _ : ι => m + 1)
        (eqInlSub (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) * A) := by
      simp only [arg18]
      ring
    rw [e]
    exact mul_mem_vanishAt_dep (zero_le_indWt _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => mem_wtLT_dep_iff.2 fun a ha =>
    (mem_wtLE_dep_iff.1 (mul_mem_wtLE_dep_add (h8 J) hA) a ha).trans_lt hN, ?_⟩
  exact mem_absAtom_foldrSup _ _ (h9 _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact h9 g

end ExplicitBounds2.NSAux11
