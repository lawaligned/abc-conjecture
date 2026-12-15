import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section spanWtGEUnit
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (Alg K dep)}

omit [Fact p.Prime] in
theorem wdeg_one_single_one_eq_one (v : VarT dep) :
    wdeg p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [wdeg, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, varWt]

theorem one_alg_dep_mem {t : ℝ} (ht : t ≤ 0) : (1 : Alg K dep) ∈ spanWtGEUnit p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [mem_wtGE_dep_iff]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [wdeg] using ht

theorem mem_spanWt_dep {t : ℝ} (ht : t ≤ 0) (Q : Alg K dep) : Q ∈ spanWtGEUnit p K dep n f t := by
  simpa using (spanWtGEUnit p K dep n f t).mul_mem_left Q (one_alg_dep_mem ht)

theorem spanWt_dep_le_spanWt {s t : ℝ} (h : s ≤ t) : spanWtGEUnit p K dep n f t ≤ spanWtGEUnit p K dep n f s := by
  unfold spanWtGEUnit
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [mem_wtGE_dep_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem spanWt_dep_mul_spanWt (s t : ℝ) :
    spanWtGEUnit p K dep n f s * spanWtGEUnit p K dep n f t ≤ spanWtGEUnit p K dep n f (s + t) := by
  unfold spanWtGEUnit
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mul_mem_wtGE_dep hA hB, by simp⟩

theorem coeff_mem_spanWt_dep {j : ℕ} (hj : j < n) :
    f.coeff j ∈ spanWtGEUnit p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : VarT (fun _ : Unit => n)) : Alg K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact eq_one_coeff_one _ _⟩)
  rw [mem_wtGE_dep_iff]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (wdeg_one_single_one_eq_one (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : VarT (fun _ : Unit => n))).ge

variable (p K dep n f) in
def carrierEqAbsMonDep (t : ℝ) : AddSubgroup (Alg (Alg K dep) dep) where
  carrier := {G | ∀ J : Mon dep, G.coeff J ∈ spanWtGEUnit p K dep n f (t - wdeg p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : Alg (Alg K dep) dep).coeff J = 0 from map_zero (lcoeff (Alg K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (Alg K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (Alg K dep) J) G]
    exact neg_mem (hG J)

theorem mem_carrierEq_dep_iff_mon_dep_coeff {t : ℝ} {G : Alg (Alg K dep) dep} :
    G ∈ carrierEqAbsMonDep p K dep n f t ↔ ∀ J : Mon dep, G.coeff J ∈ spanWtGEUnit p K dep n f (t - wdeg p 1 J) :=
        Iff.rfl

theorem mem_carrierEq_dep {t : ℝ} (ht : t ≤ 0)
    (G : Alg (Alg K dep) dep) : G ∈ carrierEqAbsMonDep p K dep n f t :=
  mem_carrierEq_dep_iff_mon_dep_coeff.2 fun J => mem_spanWt_dep
    (by linarith [zero_le36 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem carrierEq_dep_le_carrierEq {s t : ℝ} (h : s ≤ t) : carrierEqAbsMonDep p K dep n f t ≤ carrierEqAbsMonDep p K dep n f s :=
  fun _ hG => mem_carrierEq_dep_iff_mon_dep_coeff.2 fun J => spanWt_dep_le_spanWt (by linarith) (mem_carrierEq_dep_iff_mon_dep_coeff.1 hG J)

theorem mul_mem_carrierEq_dep {s t : ℝ} {G H : Alg (Alg K dep) dep} (hG : G ∈ carrierEqAbsMonDep p K dep n f s)
    (hH : H ∈ carrierEqAbsMonDep p K dep n f t) : G * H ∈ carrierEqAbsMonDep p K dep n f (s + t) := by
  classical
  rw [mem_carrierEq_dep_iff_mon_dep_coeff]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have tendstoAtTop : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - wdeg p 1 J = (s - wdeg p 1 x.1) + (t - wdeg p 1 x.2) := by
    rw [← tendstoAtTop, wdeg_add_eq_wdeg_add_wdeg]
    ring
  rw [hd]
  exact spanWt_dep_mul_spanWt _ _ (Ideal.mul_mem_mul (mem_carrierEq_dep_iff_mon_dep_coeff.1 hG x.1) (mem_carrierEq_dep_iff_mon_dep_coeff.1 hH x.2))

theorem pow_mem_carrierEq_dep {t : ℝ} {G : Alg (Alg K dep) dep} (hG : G ∈ carrierEqAbsMonDep p K dep n f t) (k : ℕ) :
    G ^ k ∈ carrierEqAbsMonDep p K dep n f (k * t) := by
  induction k with
  | zero => exact mem_carrierEq_dep (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_carrierEq_dep ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem prod_mem_carrierEq_dep {σ : Type} (s : Finset σ) (g : σ → Alg (Alg K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ carrierEqAbsMonDep p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ carrierEqAbsMonDep p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_carrierEq_dep (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_carrierEq_dep (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end spanWtGEUnit

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (ModP.Fbar p)}

variable (p n α β) in
def eqEq2 : NSAux32.RFiltration (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n)) where
  F x := carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := mem_carrierEq_dep (by simp) _
  mul := by
    intro x y a b ha hb
    have h := mul_mem_carrierEq_dep ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem eqEq_sub_one_mul (j : ℕ) : (eqEq2 p n α β).F (-1 * (p : ℤ) ^ j) =
    carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem leCoeff_eqEq_zero2 (m : ℕ) (a : WittVector p (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) :
    NSAux32.LeCoeffMemMulPow (eqEq2 p n α β) 0 m a :=
  fun _ _ => mem_carrierEq_dep (by simp) _

theorem leCoeff_eqEq_sub_one (m : ℕ) (l : Fin 2) :
    NSAux32.LeCoeffMemMulPow (eqEq2 p n α β) (-1) m (genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) l) := by
  intro j _
  rw [eqEq_sub_one_mul]
  by_cases hj : j < n
  · have hc : (genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : VarT (defMapAlgebraFact n)) : Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n)) := by
      simp [genPt, defMapAlgebraFact, hj]
    rw [hc, mem_carrierEq_dep_iff_mon_dep_coeff]
    intro J
    erw [coeff_X']
    split_ifs with tendstoAtTop
    · subst tendstoAtTop
      exact one_alg_dep_mem (sub_nonpos.2
        (wdeg_one_single_one_eq_one (p := p) (dep := defMapAlgebraFact n) (⟨(l, j), hj⟩ : VarT (defMapAlgebraFact n))).ge)
    · exact zero_mem _
  · have hc : (genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) l).coeff j = 0 := by
      simp [genPt, defMapAlgebraFact, hj]
    rw [hc]
    exact zero_mem _

theorem leCoeff_eqEq_sub_one_map_alg_fbar {m : ℕ} (hm : m < n) :
    NSAux32.LeCoeffMemMulPow (eqEq2 p n α β) (-1) m
      (WittVector.map (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
        (mapAlgebraMapFbar p n α β)) := by
  intro j hj
  rw [eqEq_sub_one_mul, WittVector.map_coeff, mem_carrierEq_dep_iff_mon_dep_coeff]
  intro J
  rw [coeff_C]
  split_ifs with tendstoAtTop
  · subst tendstoAtTop
    rw [show wdeg p 1 (0 : Mon (defMapAlgebraFact n)) = 0 by simp [wdeg], sub_zero]
    exact coeff_mem_spanWt_dep (hj.trans_lt hm)
  · exact zero_mem _

theorem field_defMap_fbar_mapAlgebra {j : ℕ} (hj : j < n) :
    field42 p (defMapAlgebraFact n) (ModP.Fbar p) ((mapAlgebraMapFbar p n α β).coeff j) ∈
      carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (ModP.Fbar p),
      WittVector.map (field42 p (defMapAlgebraFact n) (ModP.Fbar p) :
        Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
        (WittVector.map (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n))) γ) =
      WittVector.map (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (ModP.Fbar p),
      WittVector.map (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
        (WittVector.map (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n))) γ) =
      WittVector.map (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (field42 p (defMapAlgebraFact n) (ModP.Fbar p) :
        Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
        (genPt p (defMapAlgebraFact n) (ModP.Fbar p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
          (genPt p (defMapAlgebraFact n) (ModP.Fbar p) l) + genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) l) :=
    fun l => truncate_dep_map_dep (K := ModP.Fbar p) (dep := defMapAlgebraFact n)
      (WittPt.map (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
        (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) + genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n))) l
  have key : WittVector.truncate n
      (WittVector.map (field42 p (defMapAlgebraFact n) (ModP.Fbar p) :
        Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n)) (mapAlgebraMapFbar p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
          (mapAlgebraMapFbar p n α β) +
        (WittVector.map (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) α *
            genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) 0 +
          WittVector.map
              (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) β *
            genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) 1)) := by
    simp only [mapAlgebraMapFbar, map_add, map_mul, hα, hα', ht]
    ring
  have hc : field42 p (defMapAlgebraFact n) (ModP.Fbar p) ((mapAlgebraMapFbar p n α β).coeff j) =
      (WittVector.map (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
          (mapAlgebraMapFbar p n α β) +
        (WittVector.map (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) α *
            genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) 0 +
          WittVector.map
              (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) β *
            genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : NSAux32.LeCoeffMemMulPow (eqEq2 p n α β) (-1) j
      (WittVector.map (C : Alg (ModP.Fbar p) (defMapAlgebraFact n) →+* Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))
          (mapAlgebraMapFbar p n α β) +
        (WittVector.map (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) α *
            genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) 0 +
          WittVector.map
              (algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n))) β *
            genPt p (defMapAlgebraFact n) (Alg (ModP.Fbar p) (defMapAlgebraFact n)) 1)) :=
    (leCoeff_eqEq_sub_one_map_alg_fbar hj).add ((((leCoeff_eqEq_zero2 j _).mul (leCoeff_eqEq_sub_one j 0)).add
      ((leCoeff_eqEq_zero2 j _).mul (leCoeff_eqEq_sub_one j 1))).aux409 (by norm_num))
  have h := hI j le_rfl
  rw [eqEq_sub_one_mul] at h
  rw [hc]
  exact h

theorem field_defMap_fbar_unit {ν : ℝ} {A : Alg (ModP.Fbar p) (fun _ : Unit => n)}
    (hA : A ∈ wtGE p (fun _ : Unit => n) (ModP.Fbar p) 1 ν) :
    field42 p (defMapAlgebraFact n) (ModP.Fbar p)
            (ev (ModP.Fbar p) (fun _ : Unit => n) (fun _ => mapAlgebraMapFbar p n α β) A) ∈
      carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ν := by
  rw [mem_wtGE_dep_iff] at hA
  have h6 : ∀ a ∈ A.support, field42 p (defMapAlgebraFact n) (ModP.Fbar p)
      (ev (ModP.Fbar p) (fun _ : Unit => n) (fun _ => mapAlgebraMapFbar p n α β) (monomial a (A.coeff a))) ∈
        carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ν := by
    intro a ha
    have x2 := prod_mem_carrierEq_dep (p := p) (K := ModP.Fbar p) (dep := defMapAlgebraFact n) (n := n)
      (f := mapAlgebraMapFbar p n α β) a.support
      (fun v => field42 p (defMapAlgebraFact n) (ModP.Fbar p) ((mapAlgebraMapFbar p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => pow_mem_carrierEq_dep (field_defMap_fbar_mapAlgebra v.2) _)
    have h8 : wdeg p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, varWt]
    have heq : field42 p (defMapAlgebraFact n) (ModP.Fbar p)
        (ev (ModP.Fbar p) (fun _ : Unit => n) (fun _ => mapAlgebraMapFbar p n α β) (monomial a (A.coeff a))) =
        algebraMap (ModP.Fbar p) (Alg (Alg (ModP.Fbar p) (defMapAlgebraFact n)) (defMapAlgebraFact n)) (A.coeff a) *
          ∏ v ∈ a.support, field42 p (defMapAlgebraFact n) (ModP.Fbar p) ((mapAlgebraMapFbar p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine carrierEq_dep_le_carrierEq ?_ (mul_mem_carrierEq_dep (mem_carrierEq_dep (t := 0) le_rfl _) x2)
    rw [zero_add, ← h8]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ h6
end linear

theorem factPrime139 : FactPrimeWittVectorFbarAlg := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : field42 p (defMapAlgebraFact n) (ModP.Fbar p) Q ∈
      carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ν := by
    unfold spanWtGEUnit at hQ
    refine Submodule.span_induction
      (p := fun x _ => field42 p (defMapAlgebraFact n) (ModP.Fbar p) x ∈
        carrierEqAbsMonDep p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact field_defMap_fbar_unit hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := mul_mem_carrierEq_dep
          (mem_carrierEq_dep (t := 0) le_rfl (field42 p (defMapAlgebraFact n) (ModP.Fbar p) r)) hx
      rwa [zero_add] at h
  rw [eq_field_dep_coeff]
  exact spanWt_dep_le_spanWt (by linarith) (mem_carrierEq_dep_iff_mon_dep_coeff.1 hcop I)

end ExplicitBounds2.RothTheorem2

end
