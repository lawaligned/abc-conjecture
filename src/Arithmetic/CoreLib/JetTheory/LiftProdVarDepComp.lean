module
public import Arithmetic.CoreLib.JetTheory.DepLeMem

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSDepLeMem
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def eq37 {t : Mon dep →₀ E} (ht : ZeroEqOneAddWittPt p K t) (f : A →ₐ[K] E) : fn2 K A (ι → ℕ) where
  G S := (fn256 p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [pdeg_zero_mon_dep_eq_zero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem4 h hx hy

theorem mem_iff_mem2 {t : Mon dep →₀ E} (ht : ZeroEqOneAddWittPt p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (eq37 ht f).G S ↔ f x ∈ fn256 p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : Mon (oneAddOne dep) →₀ E} {f : A →ₐ[K] E}

theorem aux426 (hc : ZeroEqOneEqOne p c) (ht : ZeroEqOneAddWittPt p K t)
    (h8 : ∀ I (β : VarT dep), p ^ (D + β.1.2 + 1) ≤ pdeg p I β → t I = 0) (hf : Function.Injective f)
    {T : Alg A (oneAddOne dep)} (hT : ZeroConstantCoeffEq p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (h6 : ∀ y : WittPt p (VarT dep) K, f (ev A (oneAddOne dep) (WittPt.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, Struct4 p (eq37 ht f) D n ∧ (∀ β : VarT dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : VarT dep → ℤ, val t (intPt p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, fn13 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : VarT dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.aux228 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h8 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : spanAbsExistsPdegEq p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_iff_mem2 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : fn256 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h8 I β hI
    rw [map_zero]
    exact hb ((mem_iff_mem2 ht).1 hx)
  · rw [← h6, WittPt.map_intPt_eq_intPt, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => dep_intPt_dep_eq (eq_zero43 K) z β i _

omit [CharP K p] in
theorem mem_iSup_mem_abs {ht : ZeroEqOneAddWittPt p K t} {S : Mon dep → Prop} {x : A}
    (hx : x ∈ ((eq37 ht f).pullback (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, eqGtEqPowMul p K D t s := by
  refine (Submodule.span_le.2 ?_ : fn256 p K t _ ≤ _) ((mem_iff_mem2 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => eqGtEqPowMul p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem lift_prodVar_dep_comp (hc : ZeroEqOneEqOne p c) {ht : ZeroEqOneAddWittPt p K t} {n : VarT dep → ℕ → A} (h : Struct4 p (eq37 ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : DepLeMem p c (eq37 ht f) D n M' ν) {M : ℕ} (hM : ∀ β : VarT dep, D + β.1.2 + 1 ≤ M)
    (h6 : ∀ z : VarT dep → ℤ, val t (intPt p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, fn13 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (prodVarTDep p dep c K) (f.comp (aeval fun β : VarT dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  mem6 β := by
    refine (mem_iff_mem2 ht).1 ((eq37 ht f).mono ?_ (h.add_mem_pullback_shift β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact mem_iSup_mem_abs (g.lead h hc a)
  point z := by
    have hR : ZeroAddImp fun u w : VarT dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, prodMemRangeOneAdd p c D n β (z β.1.1)), (mem_iff_mem2 ht).1 ?_, ?_⟩
    · have := (eq37 ht f).prod_mem_sum_mem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => prodMemRangeOneAdd p c D n β (z β.1.1)) fun β _ => (eq37 ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.prodMem_mem_eq_gt hc β _)
      rwa [Finset.univ_sum_single fun β : VarT dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : VarT dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (prodVarTDep p dep c K z) =
          ∏ β : VarT dep, fn13 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [prodVarTDep, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, eq_map, intPt, map_intCast, RingHom.coe_coe, aeval_X]
      rw [h6, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.prod_mem_range_one hc β (z β.1.1) (hM β)]
      exact (mem_iff_mem2 ht).1 (g.eqEq4 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.coeff_zero_eq_one hc β
    refine ⟨f (prodMemRangeOneAdd p c D n β ((p : ℤ) ^ β.1.2)), (mem_iff_mem2 ht).1 (h.prodMem_mem_eq_gt hc β _), q, hq, ?_⟩
    rw [h6, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.prod_mem_range_one hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => zero_wittVector_eq_one hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end CoreLib.JetTheory.Jet.NSDepLeMem
