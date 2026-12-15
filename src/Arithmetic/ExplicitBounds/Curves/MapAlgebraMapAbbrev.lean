import Arithmetic.ExplicitBounds.AevalOneMapEqAevalOneMap
import Arithmetic.ExplicitBounds.NatDegreeLeAnd
import Arithmetic.ExplicitBounds.Curves.IsHomogeneousMul
import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

section

def oneAddSumMem {F : Type} [Field F] [NumberField F] (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F) : ℝ :=
  1 + sumMemSupport6 G + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam + Real.log |(discr F : ℝ)|

abbrev mapAlgebraMapAbbrev {F : Type} [Field F] [NumberField F] (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (mvPolynomialFinSection F)[X] :=
  finBoolCubeAdd.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev mapFieldTheorem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (Fbar p)) (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (mvPolynomialFinSection (Fbar p))[X] :=
  (finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map field10)

theorem mapField_eq_map_comp {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (Fbar p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    mapFieldTheorem σ G = G.map (MvPolynomial.map (field10.comp σ)) := by
  rw [mapFieldTheorem, Polynomial.map_map]
  congr 1
  ext <;> simp

def normMvPolynomialFinTheoremCommRing {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem map_normMv_eq_normMv :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (normMvPolynomialFinTheoremCommRing G H) =
        normMvPolynomialFinTheoremCommRing (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => ExplicitBounds2.norm_eq_norm_map (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem zero_le12 (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem zero_eq_zero2 : AbcStatement2.ht (0 : F) = 0 := by
  simp [AbcStatement2.ht]

theorem zero_le53 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP3 P :=
  Finset.sum_nonneg fun _ _ => zero_le12 _

theorem zero_le_sumMem6 (G : (mvPolynomialFinSection F)[X]) : 0 ≤ sumMemSupport6 G :=
  Finset.sum_nonneg fun _ _ => zero_le53 _

theorem zero_le15 (f : F[X]) : 0 ≤ hU2 f :=
  Finset.sum_nonneg fun _ _ => zero_le12 _

end

theorem zero_le_log_abs_discr_abs (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def sumMemSupport2 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mulSumMemZeroAddMul (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * sumMemSupport2 0 G + C (MvPolynomial.C β) * sumMemSupport2 1 G +
    C lam * derivative G

private theorem sumMem_coeff_eq_pderiv (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (sumMemSupport2 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [sumMemSupport2, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem coeff_eq_zero3 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem mvPolynomial_fin_add_one (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem mulSum_coeff_eq_mul (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mulSumMemZeroAddMul G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mulSumMemZeroAddMul, coeff_add, coeff_C_mul, sumMem_coeff_eq_pderiv, coeff_derivative]

theorem mulSum_map_eq_mulSum {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (mulSumMemZeroAddMul G α β lam).map (MvPolynomial.map f) =
      mulSumMemZeroAddMul (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, mulSum_coeff_eq_mul, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem mulSum_coeff_eq_zero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (mulSumMemZeroAddMul G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero3 hG h, map_zero]
  simp [mulSum_coeff_eq_mul, hp, coeff_eq_zero3 hG (Nat.lt_succ_of_le hi)]

theorem mulSum_coeff_isHomogeneous_mul {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (isHomogeneousSubOne2 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mulSumMemZeroAddMul G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have h6 := hG.leCoeffIsHomogeneous i hi.le
    have hd := (isHomogeneousSubOne2.mul ((hG.leCoeffIsHomogeneous (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [mulSum_coeff_eq_mul, mvPolynomial_fin_add_one]
    rw [h1] at h6
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (pderiv_isHomogeneous_sub_one h6 k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [mulSum_coeff_eq_zero hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem covec_map {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree a N G) (φ : R →+* K) :
    Covec a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.leCoeffIsHomogeneous i hi).map φ

theorem covec_map2 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (mvPolynomialFinSection K)[X]}
    (hG : Covec a N G) : Covec a N (G.map (MvPolynomial.map f)) :=
  covec_map ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem covec_mapAlgebra_finBool {a N : ℕ} {finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MonicNatDegree_eqNatDegree
    a N finBoolCubeAdd) :
    Covec a N (mapAlgebraMapAbbrev finBoolCubeAdd) :=
  covec_map hG _

end

section

theorem monicNat2 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : MonicNatDegree_eqNatDegree a N (G.map (MvPolynomial.map f))) : MonicNatDegree_eqNatDegree a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => isHomogeneous hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.leCoeffIsHomogeneous i hi

theorem coeff_totalDegree_le_mul {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.leCoeffIsHomogeneous i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [coeff_eq_zero3 hG hi]

end

section
variable {R : Type} [CommRing R]

theorem le_and_zero_add {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, add_eq5 (hG.leCoeffIsHomogeneous i hi) hm⟩
  · simp [coeff_eq_zero3 hG hi] at hm

theorem zero_add_one_le2 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (le_and_zero_add hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem derivative_coeff_eq_add {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, mvPolynomial_fin_add_one]

theorem derivative_coeff_isHomogeneous_mul_sub_one_sub {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivative_coeff_eq_add]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.leCoeffIsHomogeneous (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeff_eq_zero3 hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero3 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [derivative_coeff_eq_add, coeff_eq_zero3 hG (Nat.lt_succ_of_le hi), mul_zero]

theorem varWt_coeff_eq_pderiv_coeff2 (i : Fin 2) (G : (mvPolynomialFinSection K)[X]) (n : ℕ) :
    (varWt i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  sumMem_coeff_eq_pderiv i G n

private theorem monicNat3 {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G) : MonicNatDegree_eqNatDegree a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem derivative_isHomogeneous_mul_sub {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G) :
    (eq52 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  isHomogeneous_mul hG (derivative_coeff_isHomogeneous_mul_sub_one_sub (monicNat3 hG)) fun i hi =>
    derivative_coeff_eq_zero3 (monicNat3 hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem mulVar_isHomogeneous_mul_sub {K : Type} [Field K] {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G)
    (ha : 1 ≤ a) {lam : mvPolynomialFinSection K} (isHomogeneousSubOne2 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (eq52 G (mulVarWtZero G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine isHomogeneous_mul hG
    (mulSum_coeff_isHomogeneous_mul (monicNat3 hG) ha isHomogeneousSubOne2 α β) fun i hi => ?_
  refine mulSum_coeff_eq_zero (monicNat3 hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem derivative_ne_zero2 {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} {α β : K} {lam : mvPolynomialFinSection K}
    (hD : Data2 a N G α β lam) : eq52 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have h6 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases h8 : eq52 G (mulVarWtZero G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h8]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(mulVar_isHomogeneous_mul_sub hD.form ha hD.isHomogeneousSubOne2 α β).totalDegree h8] at h
    omega

theorem eval₂_eval_mul_pow {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have upperEndToNNRealDefToNNGe : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_mul_eq_pow_mul_eval (hG.hom i upperEndToNNRealDefToNNGe), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel upperEndToNNRealDefToNNGe], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def mapAevalOne (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem mapAeval_map_eq_mapAeval {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    mapAevalOne (G.map (MvPolynomial.map φ)) = (mapAevalOne G).map (mapRingHom
        φ) := by
  rw [mapAevalOne, mapAevalOne, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem coeffOne_mapAeval_eq_sum (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    coeffOneCoeff (mapAevalOne G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [coeffOneCoeff, mapAevalOne, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem mapAeval_coeff_natDegree_le {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) (i : ℕ) : ((mapAevalOne G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := coeffOne_mapAeval_eq_sum G i j
  rw [coeffOneCoeff] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (le_and_zero_add hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem natDegree_mul_mapAeval {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) : NatDegreeLeAnd N (a * N) (mapAevalOne G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (mapAeval_coeff_natDegree_le hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem aevalOne_monic_and_aevalOne {K : Type} [Field K] {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G) :
    (Curves.aevalOne G).Monic ∧ (Curves.aevalOne G).natDegree = N ∧ NatDegreeLeAnd N (a * N)
        (Curves.aevalOne G) ∧
      CoeffNeZero a (a * N : ℕ) (Curves.aevalOne G) := by
  have h6 : (Curves.aevalOne G).natDegree = N :=
      by rw [Curves.aevalOne, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, h6, natDegree_mul_mapAeval (monicNat3 hG),
    fun i hi => ?_⟩
  have upperEndToNNRealDefToNNGe : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (h6 ▸ h))
  have h1 := mapAeval_coeff_natDegree_le (monicNat3 hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel upperEndToNNRealDefToNNGe]
  have h3 : ((Curves.aevalOne G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem eval_eval₂RenameZero_eq_eval₂ {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (eval₂RenameZero G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [eval₂RenameZero, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem eval₂RenameZero_totalDegree_le_mul {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree a N G) : (eval₂RenameZero
        G).totalDegree ≤ a * N := by
  rw [eval₂RenameZero, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have upperEndToNNRealDefToNNGe : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.leCoeffIsHomogeneous i upperEndToNNRealDefToNNGe).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le upperEndToNNRealDefToNNGe
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end ExplicitBounds2.Curves
