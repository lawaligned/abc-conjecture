import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Arithmetic.ExplicitBounds.NSElimEqGt.ElimEqGtOneVariable
import Arithmetic.ExplicitBounds.NSCommRingFin.SomeOneTheorem
import Arithmetic.ExplicitBounds.NSAux.ProdFinSubMvPolynomial

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet Polynomial
open CoreLib.ModP (Fbar)

private def inlOneDef {σ ι ψ : Type} (n : ℕ) (v : VarT fun _ : σ => n) : VarT fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def inrInlOne {ι φ ζ : Type} (n : ℕ) (f : φ) (v : VarT fun _ : ζ => n) :
    VarT fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def inrZeroPow {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : Alg (Fbar p) fun _ : ζ => n) : Alg (Fbar p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (inrInlOne n f) R

private theorem rename_eq_eq_gt_one {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (Fbar p) S]
    {n : ℕ} (z : WittPt p κ S) (g : VarT (fun _ : ι => n) → VarT fun _ : κ => n)
    (Q : Alg (Fbar p) fun _ : ι => n) :
    ev (Fbar p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem fbar_elimEq_inrZero_eq {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (Fbar p) S]
    {n : ℕ} (hn : 0 < n) (x : WittPt p ι S) (Z : φ → WittPt p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : Alg (Fbar p) fun _ : ζ => n) :
    ev (Fbar p) _ (NS393.NSElimEqGt.elimEqGtOneVariable x Z β) (inrZeroPow p hn f R) =
        fn80 (β f) R (Z f) := by
  rw [inrZeroPow, map_mul, map_pow, rename_eq_eq_gt_one]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem fbar_elimEq_rename_inlOne {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (Fbar p) S]
    {n : ℕ} (x : WittPt p (σ ⊕ ι) S) (Z : φ → WittPt p ζ S) (β : φ → WittVector p S)
    (Q : Alg (Fbar p) fun _ : σ => n) :
    ev (Fbar p) _ (NS393.NSElimEqGt.elimEqGtOneVariable x Z β) (MvPolynomial.rename (inlOneDef n) Q) =
      ev (Fbar p) _ (fun l => x (.inl l)) Q :=
  rename_eq_eq_gt_one _ _ _

private theorem wittPt_finOption_natDegree_wittVector {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ Option ν) (NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (actOnTheoremStruct : 𝒜.FieldImpMemAeval I)
    (hτ : NSCommRingFin.CommRingFinImp E τ) (hℬ : NSCommRingFin.TrivialEqValues 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : Alg K fun _ : ζ => n), (∀ i, (NSCommRingFin.derivativeProdSub ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ wtLE p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (NSCommRingFin.derivativeProdSub ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          NSCommRingFin.wtLEEqGt p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (Fbar p)} (hc : MemAevalEq I c) {m : ℕ}
    (A : Fin m → Alg (Fbar p) fun _ : σ => n) (R : Fin m → φ → Alg (Fbar p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ wtLE p _ _ 1 k) (hh : MvPolynomial σ (Fbar p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Fbar p) S] (x : WittPt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → WittPt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (Fbar p) S) (c g)
      (field3 c' x 𝒜.D).coeff 0 ≠ 0 → field8 c' x Θ 𝒜.W = 0 →
      (∀ f i, field3 c' x 𝒜.D * Z f i = field8 c' x Θ (𝒜.z f i)) →
      (∀ f, field3 c' x 𝒜.D * β f = field8 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = fn80 (β f) (R i f) (Z f)) ∧
        ev (Fbar p) _ (fun l => x (.inl l)) (inclOf p (fun _ : σ => n) _ hh) =
          ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Fbar p) Ω] (x : WittPt p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (Fbar p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (field3
        (fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (w1 : WittPt p (NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, field3 (fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g)) x ℬ.D * w1 w =
        field8 (fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g)) x 0 (ℬ.z f w)) →
      field3 (fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g)) x ℬ.D * β =
        field8 (fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ wtLE p
          (fun _ : NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ => n) (Fbar p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = fn80 β P w1) ∧
      ev (Fbar p) _ (fun l => x (.inl l)) (inclOf p (fun _ : σ => n) _ hh) =
        ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (Fbar p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g) with hc'
  have hunit : IsUnit (field3 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, x3, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : WittPt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := field3 c' x' with hχ
  set ϑ := x (.inr none) with x4
  have h8 : cc.comp χ = field3 (cc ∘ c') (cc ∘ x') := NSCommRingFin.comp_field_eq_field_comp cc c' x'
  have hc0 : MemAevalEq I (cc ∘ c') :=
    NSCommRingFin.memAeval_comp (cc.comp (WittVector.map (algebraMap (ModP.Fbar p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (x3.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h8, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have h9 : field3 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h8]; exact hD0
    exact actOnTheoremStruct Ω (cc ∘ c') (cc ∘ x') a hc0 h9 h.1 h.2
  obtain ⟨x5, h10, x6⟩ := NSCommRingFin.factPrime106 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have h11 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => x5 (finCongr h11.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h10.trans (Fintype.prod_equiv (finCongr h11) _ _ fun i => rfl)
  have h14 : Function.Injective fun i => cc (Θ i) := x6.comp (finCongr h11.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h15 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h8]
    have e1 : cc ∘ c' = algebraMap (ModP.Fbar p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact NSCommRingFin.eval₂_field_algebraMap_comp p (ModP.Fbar p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h16 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h15 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h6, x2⟩ := NSAux28.aux75 Θ ϑ u hu'
    fun h0 => h16 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with x7
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h16 (by rw [← hε i, map_mul, h0, zero_mul])
  have h17 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h14 (sub_right_inj.1 this)
  have hwt : ∀ i, (NSCommRingFin.derivativeProdSub ε i).coeff 0 ≠ 0 :=
      NSCommRingFin.derivativeProd_coeff_zero_ne p ε hε0 h17
  have h18 : (field3 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set impVariableDef := x3.unit with x8
  have h19 : (impVariableDef : WittVector p Ω) = χ 𝒜.D := x3.unit_spec
  have h20 : ∀ i, field8 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [field8, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h22 : ∀ j f w,
      χ 𝒜.D * (↑impVariableDef⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = field8 c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← h19, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have h24 : ∀ j f, χ 𝒜.D * (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = field8 c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← h19, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑impVariableDef⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) h18 (h20 j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => h22 j f w) (fun f => h24 j f)
  choose x9 h25 x10 using H2
  have h26 : ∀ (w1 : WittPt p (NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ) Ω) f, (∀ w, field3
      c' x ℬ.D * w1 w =
      field8 c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = w1 (.inl j) := by
    intro w1 f x11 j
    obtain ⟨-, -, x12⟩ := hf f
    obtain ⟨h27, -, -, -⟩ := x12 w1 x11
    rw [hW] at h27
    exact (h6 j j.2).trans (h27 j).symm
  have hTU : ∀ (w1 : WittPt p (NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ) Ω) f, (∀ w, field3 c' x
      ℬ.D * w1 w =
      field8 c' x 0 (ℬ.z f w)) → cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) * cc (w1
          (.inr (.inr ()))) = 1 := by
    intro w1 f x11
    obtain ⟨-, -, x12⟩ := hf f
    obtain ⟨-, -, -, x13⟩ := x12 w1 x11
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (h26 w1 f x11), x13, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨x14, h28⟩ := hunit
  have h29 : ∀ w, field3 c' x ℬ.D * ((↑x14⁻¹ : WittVector p Ω) * field8 c' x 0
      (ℬ.z f₀ w)) =
      field8 c' x 0 (ℬ.z f₀ w) := fun w => by rw [← h28, Units.mul_inv_cancel_left]
  have h30 : cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ h29
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h33 : cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (NSCommRingFin.derivativeProdSub ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (NSCommRingFin.derivativeProdSub ε j).coeff 0 ^ (E * p ^ (n - 1)) * x9 j i, ?_, ?_⟩
  · intro i f w1 β x11 hβ
    obtain ⟨x15, x16, x12⟩ := hf f
    obtain ⟨h27, h34, h35, -⟩ := x12 w1 x11
    rw [hW] at h27 h34 h35
    set h36 := x15.unit with x17
    have h37 : (h36 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := x15.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑h36⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑impVariableDef⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with h38
    have hβ' : β = ↑impVariableDef⁻¹ * ↑h36 := by
      have := x16 β hβ
      rw [← h19, ← h37] at this
      rw [← this, Units.inv_mul_cancel_left]
    have h39 : ∀ j, (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', h38, Option.elim]
        calc (↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑impVariableDef⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑h36⁻¹ * ↑h36) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : Alg (Fbar p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (NSCommRingFin.someOneTheorem n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have h40 : R' ∈ wtLE p _ (Fbar p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_mem_wtLE_dep_add (NSCommRingFin.rename_someOne_mem_wtLE p _ (hR i f)) (NSCommRingFin.zero_alg_eq_gt p _
          hn none)
    have hy : ∀ j, x9 j i = β.coeff 0 ^ p ^ (n - 1) * ev (Fbar p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (Fbar p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (Fbar p) (fun _ : ζ => n) (fun w => (↑impVariableDef⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [h25 j i f, fn80, h39 j, e1, mul_pow]
      ring
    have h41 : ∀ j w, ε j ^ M * Z' j w = ∑ l, w1 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact NSAux28.pow_mul_inv_mul h36 (ε j) _ _ _
          (x2 M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) h35
      | some w =>
        exact NSAux28.pow_mul_inv_mul impVariableDef (ε j) _ _ _
          (x2 M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h34 w)
    have key := tr p (Fbar p) (NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ) (Option ζ) Ω w1 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h26 w1 f x11 ⟨j, hj⟩⟩) h41 h40
    obtain ⟨P₁, hP₁, x18⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mul_mem_wtLE_dep_add (NSCommRingFin.zero_alg_eq_gt p (Fbar p) hn (.inr (.inr ()) :
        NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (Fbar p) (fun _ : NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ => n) w1
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (w1 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (w1 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU w1 f x11)]
        rfl
      rw [fn80, map_mul, map_pow, hX, ht]
      erw [x18]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (Fbar p) _ (fun l => x (.inl l)) (inclOf p (fun _ : σ => n) _ hh) =
        ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) * x9 j i := x10
    symm
    calc ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (NSCommRingFin.derivativeProdSub ε j).coeff 0 ^ (E * p ^ (n - 1)) * x9 j i)
        = (cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (NSCommRingFin.derivativeProdSub ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) * x9 j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, NSCommRingFin.derivativeProdSub ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (NSCommRingFin.derivativeProdSub ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (Fbar p) _ (fun l => x (.inl l)) (inclOf p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← h33, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h30), one_mul]

private theorem existsFin10 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ Option ν) (NSCommRingFin.FinOptionFin 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (actOnTheoremStruct : 𝒜.FieldImpMemAeval I)
    (hτ : NSCommRingFin.CommRingFinImp E τ) (hℬ : NSCommRingFin.TrivialEqValues 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : Alg K fun _ : ζ => n), (∀ i, (NSCommRingFin.derivativeProdSub ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ wtLE p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (NSCommRingFin.derivativeProdSub ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          NSCommRingFin.wtLEEqGt p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (Fbar p)} (hc : MemAevalEq I c)
    (imp : ExistsFinImpAlgFbar 𝒜 p n k e c) : ExistsFinImpAlgFbar ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, x3, H⟩ := imp
  have hA : ∀ i, A i ∈ wtLE p _ (Fbar p) 1 ((kt : ℕ) : ℝ) := fun i =>
    mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 (x3 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases NS393.NSElimEqGt.of_fbar_wittPt ℬ hℬ.trivial p n hn c with
    h8 | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, x4, x5, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (h8 S x) hD
  obtain ⟨q₀, hq₀, h9⟩ :=
    wittPt_finOption_natDegree_wittVector hn hM actOnTheoremStruct hτ hℬ tr hc A R (fun i f => (x3 i).2 f) hh H Ω x₀ hinj x4
  choose P hP x6 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (x5 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ eqGt5 hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ eqGt5 hβ
  refine ⟨fun i => fn80 (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (inrZeroPow p hn f₀ (P i f₀) - inrZeroPow p hn f (P i f))
      (by rw [map_sub, fbar_elimEq_inrZero_eq, fbar_elimEq_inrZero_eq, ← x6, ← x6, sub_self])
    rwa [map_sub, fbar_elimEq_inrZero_eq, fbar_elimEq_inrZero_eq, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (inlOneDef n) (inclOf p _ _ hh) -
        ∑ i, MvPolynomial.rename (inlOneDef n) (A i) * inrZeroPow p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, fbar_elimEq_rename_inlOne, fbar_elimEq_inrZero_eq, ← x6]; rw [h9, sub_self])
    simpa only [map_sub, map_sum, map_mul, fbar_elimEq_rename_inlOne, fbar_elimEq_inrZero_eq, sub_eq_zero] using this

private theorem pow_coeff_zero_eq_coeff_zero_pow2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem MonotoneAndAddPow.add_le8 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold addPowAdd at h2
  omega

private theorem MonotoneAndAddPow.mul_add_le2 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem MonotoneAndAddPow.pow_pow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.add_le8 _)

private theorem Pred28.mul_mul_div_le_div {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have h8 : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.pow_pow b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.add_le8 b))
  have hy : G b + 2 ≤ G (G b) := hG.add_le8 _
  have hb : b + 2 ≤ G b := hG.add_le8 b
  have hd := hG.mul_add_le2 (G (G b))
  have := h.2 b
  omega

theorem predImp16 : PredImpLeImp2 := by
  intro a G G' x3 x4 N M n k hna hn
  obtain ⟨E, k₀, h8, hE, tr⟩ := x4 N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := x3.mul_mul_div_le_div (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at h8
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM actOnTheoremStruct hτ hℬ p _ c e hc imp
  subst hN
  refine existsFin10 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM actOnTheoremStruct hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw h6 x2 hR
  have key := tr p K η ζ' Ω x ε Z b R hw h6 x2 hR
  convert key using 2 with i
  rw [pow_coeff_zero_eq_coeff_zero_pow2, pow_mul]

end ExplicitBounds2.NS393.Zero4
