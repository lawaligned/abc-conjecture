import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffMem
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime
import Arithmetic.ExplicitBounds.NSCommRingFin.SumDerivativeProdPowCoeff
import Arithmetic.ExplicitBounds.NSCommRingFin.EqOneCoeffOne
import Arithmetic.ExplicitBounds.NSAux.ProdFinSubMvPolynomial
import Arithmetic.ExplicitBounds.NSAddVerschiebungPow.WittVectorEqProdSub
import Arithmetic.CoreLib.JetTheory.MonomialOneMemVanishAtDepIndWt
import Arithmetic.ExplicitBounds.NSCommRingFin.ExistsFact
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime2
import Arithmetic.ExplicitBounds.NSCommRingFin.SumMemWtLE
import Arithmetic.ExplicitBounds.NSAddVerschiebungPow.EvalCoeffEqEval

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial

variable {γ ι : Type}

theorem comp_field_eq_field_comp {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (field3 c x) = field3 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [field3]) fun i => by cases i <;> simp [field3]

theorem memAeval_comp {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : MemAevalEq I c) : MemAevalEq I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem eval₂_field_algebraMap_comp (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : WittPt p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (field3 (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → Alg K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* Alg K
      fun _ : ι => n := field3 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : Alg K (fun _ : ι => n) →ₐ[K] (Alg K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : Alg K (fun _ : ι => n) →+* (Alg K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, field3]) fun i => ?_
    rcases i with g | l
    · simp [h, field3, φ]
    · have h8 : (⟨(e l, 0), hn⟩ : VarT fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : VarT fun _ : ι => n => w.1.1) h')
      simp only [h, field3, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (h8 h').elim)
  have hQ : (φ : Alg K (fun _ : ι => n) →+* (Alg K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : Alg K (fun _ : ι => n) →+* (Alg K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have h8 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have h6 : (ev K (fun _ : ι => n) x : Alg K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (field3 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, field3]) fun i => ?_
      rcases i with g | l
      · simp [h, field3, ev]
      · simp only [h, field3, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← h6]
  exact (map_ne_zero_iff _ hx).2 h8

def someOneTheorem {ζ : Type} (n : ℕ) (v : VarT fun _ : ζ => n) : VarT fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem injective_someOne_eq {ζ : Type} (n : ℕ) : Function.Injective (someOneTheorem (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem rename_someOne_mem_wtLE (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : Alg K fun _ : ζ => n} (hR : R ∈ wtLE p _ K 1 k) :
    MvPolynomial.rename (someOneTheorem n) R ∈ wtLE p _ K 1 k := by
  classical
  refine mem_wtLE_dep_iff.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (injective_someOne_eq n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_wtLE_dep_iff.1 hR a ha)
  rw [wdeg, wdeg, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (injective_someOne_eq n)]
  rfl

private theorem pow_sub_one_mul_div_pow_eq (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem zero_alg_eq_gt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : Alg K fun _ : ζ => n) ^ p ^ (n - 1) ∈ wtLE p _ K 1 1 := by
  have h := pow_mem_wtLE_dep (alg_mem_wtLE p K (⟨(w, 0), hn⟩ : VarT fun _ : ζ => n)) (p ^ (n - 1))
  simp only [varWt, zero_add, pow_one] at h
  rwa [pow_sub_one_mul_div_pow_eq p hn] at h

theorem derivativeProd_coeff_zero_ne (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (derivativeProdSub ε i).coeff 0 ≠ 0 := by
  have e : (derivativeProdSub ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (derivativeProdSub ε i) = _
    rw [derivativeProdSub, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem fieldIs_of_exists_zero (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.FieldImpMemAeval I → CommRingFinImp E τ →
      TrivialEqValues 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ModP.Fbar p)) f Q₀,
      MemAevalEq I c → FieldIsAlgClosedAlgebraFbarWittPt 𝒜 p n k c f Q₀ →
      ∃ R' ∈ wtLE p _ (ModP.Fbar p) 1 k', ℬ.FieldIsAlgClosedAlgebra p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := sum_derivativeProd_pow_coeff N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM actOnTheoremStruct hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine fn9 γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β h8 c' hinj hD x2 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ModP.Fbar p) Ω).injective p
  obtain ⟨u, hu, x3, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨x4, x5, x6⟩ := hf f
  obtain ⟨h9, h10, h11, x7⟩ := x6 h8 x2
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : WittPt p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := field3 c' x'
  let ϑ := x (.inr none)
  have h14 : cc.comp χ = field3 (cc ∘ c') (cc ∘ x') := comp_field_eq_field_comp cc c' x'
  have hc0 : MemAevalEq I (cc ∘ c') :=
    memAeval_comp (cc.comp (WittVector.map (algebraMap (ModP.Fbar p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (x3.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h14, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact actOnTheoremStruct Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← h14]) h.1 h.2
  obtain ⟨x8, h15, x9⟩ := factPrime106 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have h16 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => x8 (finCongr h16.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h15.trans (Fintype.prod_equiv (finCongr h16) _ _ fun i => rfl)
  have h17 : Function.Injective fun i => cc (Θ i) := x9.comp (finCongr h16.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have h18 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h14,
      show cc ∘ c' = algebraMap (ModP.Fbar p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact eval₂_field_algebraMap_comp p (ModP.Fbar p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h19 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h18 hu0
  obtain ⟨hε, x10, x11⟩ := ExplicitBounds2.NSAux28.aux75 Θ ϑ u (by rwa [← hW])
    fun h0 => h19 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h19 (by rw [← hε i, map_mul, h0, zero_mul])
  have h20 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact h17 (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at h9 h10 h11
  have h22 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = h8 (.inl j) :=
    fun j => (x10 j j.2).trans (h9 j).symm
  obtain ⟨R, h24, hR⟩ := fibre Ω x' hD0
  set impVariableDef := x3.unit
  set h25 := x4.unit
  have h26 : (impVariableDef : WittVector p Ω) = χ 𝒜.D := x3.unit_spec
  have h27 : (h25 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := x4.unit_spec
  set arg77 : Fin 𝒜.W.natDegree → WittPt p ζ Ω := fun i w => ↑impVariableDef⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h25⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (arg77 i)
  have h28 : ∀ i, field8 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [field8, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h29 : ∀ i w, χ 𝒜.D * arg77 i w = field8 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h26, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have h30 : ∀ i, χ 𝒜.D * (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = field8 c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← h26, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑impVariableDef⁻¹ * ↑h25 := by
    have := x5 β hβ
    rw [← h26, ← h27] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h33 : cc β ≠ 0 := by rw [hβ']; exact ((impVariableDef⁻¹ * h25).isUnit.map cc).ne_zero
  have h34 : ∀ i, cc (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑h25⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : Alg (ModP.Fbar p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (someOneTheorem n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have h35 : R' ∈ wtLE p _ (ModP.Fbar p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_wtLE_dep_add (rename_someOne_mem_wtLE p _ h24) (zero_alg_eq_gt p _ hn none)
  have h6 : ∀ i, ev (ModP.Fbar p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ModP.Fbar p) _ (arg77 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ModP.Fbar p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have h36 : ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ModP.Fbar p) _ (arg77 i) R :=
      hR (Θ i) _ (arg77 i) (h28 i) (h29 i) (h30 i)
    rw [h6, h36, h34 i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ h33), mul_comm]
  have h37 : ∀ i w, ε i ^ M * Z' i w = ∑ j, h8 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact ExplicitBounds2.NSAux28.pow_mul_inv_mul h25 (ε i) _ _ _
        (x11 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h11
    · exact ExplicitBounds2.NSAux28.pow_mul_inv_mul impVariableDef (ε i) _ _ _
        (x11 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h10 w)
  have key := trace p (ModP.Fbar p) _ (Option ζ) Ω h8 ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (derivativeProd_coeff_zero_ne p ε hε0 h20) (fun j hj => ⟨.inl ⟨j, hj⟩, h22 ⟨j, hj⟩⟩)
    h37 h35 hy
  have hTU : cc (∑ i, derivativeProdSub ε i ^ E) * cc (h8 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext h22, x7, map_one]
  have hU : cc (h8 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ wtLEEqGt p (ModP.Fbar p) n h8 1 := by
    have := pow_mem_wtLE_mul
      (ltCoeff_one (p := p) (ModP.Fbar p) n h8 (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, pow_sub_one_mul_div_pow_eq p hn] at this
  refine ⟨_, monotone_wtLE p (ModP.Fbar p) n h8 ?_ (mul_mem_wtLE_add hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (h8 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, derivativeProdSub ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (h8 _) ^ _), ← mul_pow, mul_comm (cc (h8 _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ h33)]

end ExplicitBounds2.NSCommRingFin
