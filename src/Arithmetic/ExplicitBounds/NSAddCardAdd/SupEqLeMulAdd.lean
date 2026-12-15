import Arithmetic.ExplicitBounds.NSAddCardAdd.MvPolynomialIdealMvPolynomial
import Arithmetic.ExplicitBounds.NSAddCardAdd.SumMemRange
import Arithmetic.ExplicitBounds.NSAlgAlgEq.EqCarrierEqAbsLeCoeff

noncomputable section
namespace ExplicitBounds2.NSAddCardAdd

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NSAlgAlgEq NSEq

theorem isUnit_eq_gt_map (hfix : FactPrimeCommRingFintypeDecidableEq)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : MvPolynomialFinPolynomial γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : CommRingImpFin 𝓜 I) (hC : ExistsCommRingImp 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n)
    (hc : MemAevalEq I c) :
    ∃ ρ : WittPt p Φ (Alg (AlgEqGt K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ K 1 (supEqGtSupEqAdd 𝓜 * wdeg p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittPt p (Fin s) A) (Θ : WittVector p A)
        (v : WittPt p Φ A), IsUnitFieldAnd 𝓜
            (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mon fun _ : Fin s => n, t ≤ wdeg p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (field60 : WittVector p A) (v' : WittPt p Φ A),
          IsUnitFieldAnd 𝓜
              (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) field60 v' ∧
          ∀ f, LtCoeffEq n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, x2, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set x3 := eq59 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have h6 : Monotone x3.F := NSAux32.monotone_eqCarrier4 _
  set v₀ : WittPt p Φ (AlgEqGt K (m + 1) Φ) := genPt p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (AlgEqGt K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (AlgEqGt K (m + 1) Φ)) (c g) with h8
  have hv₀ : ∀ f, v₀ f ∈ (eqCarrierEqAbsLeCoeff x3 m).F 1 := fun f =>
    (leCoeff_dep_mem_pow (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).aux409
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (eqCarrierEqAbsLeCoeff x3 m).F 1 := fun g =>
    monotone_eqCarrier_eq4 h6 m zero_le_one (NSAux32.LeCoeffMemMulPow.fn274 (S := AlgEqGt K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact NSAux32.mem_eqCarrier_zero3 _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (eqCarrierEqAbsLeCoeff x3 m).F 1 := fun i => hv₀ _
  have h9 : v₀ fa - v₀ fa' ∈ (eqCarrierEqAbsLeCoeff x3 m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have h10 : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (AlgEqGt K (m + 1) Φ)),
      N ∈ (eqEq2 (eqCarrierEqAbsLeCoeff x3 m) 0).F (maxOneAdd 𝓜) →
        ∀ a, NSAux32.LeCoeffMemMulPow x3 (maxOneAdd 𝓜) m (N.coeff a) := fun N hN a => by
    have := mem_eqEq_iff_coeff.1 hN a
    rwa [AddMonoidHom.zero_apply, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (AlgEqGt K (m + 1) Φ) Unit (Fin s) x3 m (maxOneAdd 𝓜) t
    (fun _ => subMulFieldCompEq 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ x2)) h6
    (fun _ => h10 _ (subMul_mem_eqEq_zero_maxOne 𝓜 (eqCarrierEqAbsLeCoeff x3 m) (monotone_eqCarrier_eq4 h6 m) hc₀ hT₀ h9
      (hv₀ x2)))
    (fun _ a ha => subMul_mem_carrierEq_unit_fin 𝓜 _ _ _ _ a ha)
  obtain ⟨η', h11⟩ := hfix p (AlgEqGt K (m + 1) Φ) Unit (Fin s) x3 m (maxOneAdd 𝓜) t
    (fun _ => subMulField 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) h6
    (fun _ => h10 _ (subMul_mem_eqEq_zero 𝓜 (eqCarrierEqAbsLeCoeff x3 m) (monotone_eqCarrier_eq4 h6 m) hc₀ hT₀
      (hv₀ fb)))
    (fun _ a ha => subMul_mem_carrierEq_unit 𝓜 _ _ _ a ha)
  set x4 := genPt p (fun _ : Fin s => m + 1) (AlgEqGt K (m + 1) Φ) with h14
  set x5 : WittVector p (AlgEqGt K (m + 1) Φ) →+*
      WittVector p (Alg (AlgEqGt K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with h15
  set ρ : WittPt p Φ (Alg (AlgEqGt K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f =>
    fn258 𝓜 (x5 ∘ c₀) (fun i => x5 (v₀ (𝓜.fr 𝓜.root i))) (x5 (v₀ fa - v₀ fa'))
      (x5 (v₀ fb)) (x5 ∘ v₀) x4 (η ()) (η' ()) f with h16
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := eqEq2 x3 ((2 * (maxOneAdd 𝓜 : ℤ)) •
      Finsupp.weight (pow4 p : VarT (fun _ : Fin s => m + 1) → ℤ))
    have hΨ : Monotone Ψ.F := monotone_eqEq2 h6 _
    have hC' : ∀ {w γ'}, w ∈ (eqCarrierEqAbsLeCoeff x3 m).F γ' → x5 w ∈ (eqCarrierEqAbsLeCoeff Ψ m).F γ' :=
        fun hw j hj => by
      change (x5 _).coeff j ∈ Ψ.F _
      rw [h15, WittVector.map_coeff]; exact mem_eqEq2 _ (hw j hj)
    have h17 : ∀ i, x4 i ∈ (eqCarrierEqAbsLeCoeff Ψ m).F 0 := fun i j hj => by
      have h : (x4 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [h14, genPt, hj]
      change (x4 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      refine hΨ (neg_nonpos.2 ?_) (mem_eqEq _ (neg_add_cancel _))
      rw [AddMonoidHom.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (zero_le_weight_pow _)
    have h18 : ∀ ζ : WittPt p Unit (Alg (AlgEqGt K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, ∀ J,
          ((ζ ()).coeff j).coeff J ∈ x3.F (2 * (maxOneAdd 𝓜 : ℤ) * ∑ k, (pdeg p J k : ℤ))) →
          ζ () ∈ (eqCarrierEqAbsLeCoeff Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (pdeg p J k : ℤ)) = Finsupp.weight (pow4 p) J :=
        (weight_pow_eq_sum J).symm
      have := h j hj J
      rw [hs] at this
      simpa using this
    have h19 : ∀ f, ρ f ∈ (eqCarrierEqAbsLeCoeff Ψ m).F (1 + (supEqGt (𝓜.el f) + 1)) := fun f =>
      mem_one_add_supEq 𝓜 (eqCarrierEqAbsLeCoeff Ψ m) (monotone_eqCarrier_eq4 hΨ m) (fun g => hC' (hc₀ g))
        (fun i => hC' (hT₀ i)) (hC' h9) (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) h17
        (h18 η fun j hj => (hη () j hj).2.1) (h18 η' fun j hj => (h11 () j hj).2.1) f
    set G := eqCarrierEqGt p (AlgEqGt K (m + 1) Φ) (Fin s) (m + 1) with x6
    have htop : ∀ w, w ∈ (eqCarrierEqAbsLeCoeff (p := p) G m).F 0 := fun w j _ => by
      simpa using mem_eqCarrier_zero2 (w.coeff j)
    set x7 := carrierEqZero_mem' (eqCarrierEqAbsLeCoeff G m) htop (-1)
    have h20 : ∀ i, x4 i ∈ x7 := fun i j hj => genPt_eq_gt_add_one_coeff_mem i hj
    have h22 : ∀ ζ : WittPt p Unit (Alg (AlgEqGt K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, (ζ ()).coeff j ∈
          wtGE p (fun _ : Fin s => m + 1) (AlgEqGt K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ x7 := fun ζ h j hj => mem_eqCarrier_add_one (h j hj)
    have h24 : ∀ f, ρ f ∈ x7 := fun f => mem30 𝓜 x7 _ _ _ _ _ h20
      (h22 η fun j hj => (hη () j hj).1) (h22 η' fun j hj => (h11 () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support,
        ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (pow4 p) a := by
      have h1 := h24 f j hj'
      have h2 : (ρ f).coeff j ∈ (NSAux32.eqCarrierEqAbsMem (AlgEqGt K (m + 1) Φ)
          fun v : VarT (fun _ : Fin s => m + 1) => -pow4 p v).F (-((p ^ j : ℕ) : ℤ)) := by
        simpa [x6, eqCarrierEqGt] using h1
      intro a ha
      have h3 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h2 a ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib,
        neg_le_neg_iff] at h3
      simpa [Finsupp.weight_apply, Finsupp.sum] using h3
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases tendstoAtTop : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 tendstoAtTop]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (pow4 p) J := hG J tendstoAtTop
      have h25 : (supEqGt (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => supEqGt (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => supEqGt (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          x3.F ((supEqGtSupEqAdd 𝓜 : ℤ) * Finsupp.weight (pow4 p) J) := by
        refine h6 ?_ (h19 f j hj' J)
        push_cast at hw ⊢
        simp only [supEqGtSupEqAdd, Pi.smul_apply, smul_eq_mul]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (supEqGt (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right
          (by linarith : (supEqGt (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => supEqGt (𝓜.el f) : ℕ) : ℤ) + 2)
          (zero_le_weight_pow (p := p) J)
        nlinarith
      have x8 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hmem
      rw [wtLE, mem_restrictSupport_iff]
      intro a ha
      have h1 : (Finsupp.weight (oneMemPow p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          supEqGtSupEqAdd 𝓜 * (Finsupp.weight (pow4 p) J : ℝ) := by
        have hc : Finsupp.weight (fun v => (oneMemPow p (m + 1) (Finset.univ : Finset Φ) v : ℤ)) a =
            (Finsupp.weight (oneMemPow p (m + 1) (Finset.univ : Finset Φ)) a : ℤ) := by
          simp [Finsupp.weight_apply, Finsupp.sum]
        exact_mod_cast hc.symm.le.trans (x8 a (Finset.mem_coe.1 ha))
      have h2 := weight_oneMem_mul_eq (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      rw [show indWt (Finset.univ : Finset Φ) = 1 from funext fun l => by simp [indWt]] at h2
      change wdeg p 1 a ≤ (supEqGtSupEqAdd 𝓜 : ℝ) * wdeg p 1 J
      refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (m + 1))
      rw [← h2, mul_assoc, wdeg_one_mul_pow_eq_mul, mul_comm (p : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg p)
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set addOneAddMulDef : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with h26
    set x9 : AlgEqGt K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with h27
    set E : (Alg (AlgEqGt K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom x9 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have m2 : MemAevalEq I addOneAddMulDef := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, x10, -, -⟩ := hH (WittVector p A) addOneAddMulDef T Θ v m2 hP.1 hP.2.1 hP.2.2
    obtain ⟨h28, hb, he⟩ := hC (WittVector p A) addOneAddMulDef T Θ v m2 hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (x5 w) = WittVector.map x9 w := fun w =>
      WittVector.ext fun j => by simp [hE, h15, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map x9 (c₀ g) = addOneAddMulDef g := fun g =>
      WittVector.ext fun j => by simp [h8, h26, h27, WittVector.map_coeff]
    have h29 : ∀ f, tr (WittVector.map x9 (v₀ f)) = tr (v f) := fun f =>
      truncate_dep_map_dep (K := K) (dep := fun _ : Φ => m + 1) v f
    have h30 : ∀ i, tr (WittVector.map E (x4 i)) = tr (ε i) := fun i =>
      truncate_add_one_map x9 ε i
    have h33 : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, h28]
    have h34 : ∀ P ∈ wtGE p (fun _ : Fin s => m + 1) (AlgEqGt K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J tendstoAtTop => ?_
      have h35 : (t : ℝ) ≤ wdeg p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 tendstoAtTop)
      have h0 := hε J h35
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have h36 : ∀ x : VarT (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      isNilpotent_one_coeff_one (K := K) ε hε
    have h37 : ∀ P : Alg (AlgEqGt K (m + 1) Φ) (fun _ : Fin s => m + 1),
        (∀ a ∈ P.support, a ≠ 0) → IsNilpotent (E P) := fun P hP => by
      have h38 : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (h36 x)
      exact mem_nilradical.1 (hle h38)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h39 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine h37 _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have h40 : wdeg p 1 (0 : Mon fun _ : Fin s => m + 1) = 0 := by simp [wdeg]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, h40] at h
      linarith
    have h41 : ∀ (ζ : WittPt p Unit (Alg (AlgEqGt K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (AlgEqGt K (m + 1) Φ))),
        (∀ j ≤ m,
          (ζ () - eval₂ x5 (Sum.elim ζ x4) N).coeff j ∈ wtGE p _ (AlgEqGt K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp x5)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ x4 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ x5 (Sum.elim ζ x4) N)) = tr 0 :=
          NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact h34 _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have h42 : tr (WittVector.map E (η ())) = tr (-v x2 *
        (field8 addOneAddMulDef (fun i => T i + ε i) (Θ + WittVector.map E (η ())) 𝓜.W -
          field8 addOneAddMulDef T Θ 𝓜.W -
          field8 addOneAddMulDef T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [h41 η _ fun j hj => (hη () j hj).2.2, eval₂Hom_subMul_eq_sub_mul_field_comp]
      simp only [map_mul, map_neg, map_sub, map_add, field_eq_field_comp, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, h29, h30, x10, h33]
    have h43 : tr (WittVector.map E (η' ())) = tr (-v fb *
        (field3 addOneAddMulDef (fun i => T i + ε i) 𝓜.dl - field3 addOneAddMulDef T 𝓜.dl) *
          (v fb + WittVector.map E (η' ()))) := by
      rw [h41 η' _ fun j hj => (h11 () j hj).2.2, eval₂Hom_subMul_eq_sub]
      simp only [map_mul, map_neg, map_sub, map_add, field_eq_field_eq, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, h29, h30, x10]
    have h44 : ∀ f, tr (WittVector.map E (ρ f)) = tr (fn258 𝓜 addOneAddMulDef T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [h16, eq_comp, Function.comp_def, s1, s2, h29, h30, x10, map_sub, h33]
    obtain ⟨field60, v', hP', x11⟩ := isUnit_add_field_and 𝓜 m fb x2 hP hinv hb he
      (fun i => h36 ⟨(i, 0), Nat.succ_pos m⟩) h39 h42 h43
    refine ⟨field60, v', hP', fun f => ?_⟩
    have h := x11 f
    rw [ltCoeff_iff_truncate_eq] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, h44]

private theorem supEq_le_mul2 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g a) :
    supEqGt a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem supEq_derivative_le_mul {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g a) :
    supEqGt (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h6 : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero h6
    have h3 := h.1
    omega

theorem supEq_le_mul_add {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : MvPolynomialFinPolynomial γ s Φ B} (h : AddCardAdd g 𝓜) :
    supEqGtSupEqAdd 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, x2, -⟩ := h
  have he : Finset.univ.sup (fun f => supEqGt (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => supEq_le_mul2 (x2 f)
  have hf : maxOneAdd 𝓜 ≤ 2 * g + 2 := by
    have := supEq_le_mul2 hW
    have := supEq_derivative_le_mul hW
    have := hdl.1
    simp only [maxOneAdd]
    omega
  simp only [supEqGtSupEqAdd]
  omega

private theorem mul_add_le4 {G G' : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.Lift G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  have h1 := NSAddLePow2.add_pow_le11 hG.1 g
  have h2 := NSAddLePow2.add_pow_le11 hG.1 (G g)
  have h3 := NSAddLePow2.pow_le_pow3 hG.1 g (by norm_num : 2 ≤ 99)
  nlinarith [hG.2 g, show G^[2] g = G (G g) from rfl]

theorem factPrime89 : FactPrimeImpFactPrimeImpLift := by
  intro hfix _ G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨supEqGtSupEqAdd 𝓜, (supEq_le_mul_add hB).trans (mul_add_le4 hG g),
    isUnit_eq_gt_map hfix 𝓜 I hH hC⟩

end ExplicitBounds2.NSAddCardAdd
