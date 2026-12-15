import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffMem

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem mul_eq6 {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem mul_eq_mul_pow {d w b t u Z c P : S} {K j : ℕ} (h6 : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h6
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem mul_eq_mul_pow2 {d w b' b t u Z c P : S} {K j : ℕ} (h6 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h6
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem eq_mul_pow {d w b t u Z g : S} {K e : ℕ} (h8 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h8
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem mul_pow_mul_eq {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem mul_pow_sub_one {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem mul_pow_eq_mul {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem sum_mem_range_add2 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def renameMapSome (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def eval₂RenameMapInr (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (renameMapSome γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem field_comp_renameMap_eq {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (field3 c x).comp (renameMapSome γ σ ν) = field3 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [field3, renameMapSome])
    (fun i => by rcases i with g | l <;> simp [field3, renameMapSome])

private theorem field_eval₂RenameMapInr_eq_map {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    field3 c x (eval₂RenameMapInr a) =
      (a.map (field3 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [eval₂RenameMapInr, hom_eval₂, field_comp_renameMap_eq, eval_map]
  simp [field3]

private theorem field_renameMap_eq_field_comp_map_some {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    field3 c x (renameMapSome γ σ ν q) = field3 c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (field_comp_renameMap_eq c x) q

variable {ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def eval₂RenameMapInrDerivativeDef : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := eval₂RenameMapInr (derivative 𝒜.W)

def natDegreeAddOne : ℕ := 𝒜.W.natDegree + M + 1

def subOnePowNatDegreeSub (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * eval₂RenameMapInr (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    eval₂RenameMapInr 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def aevalEqGtSubOneMul : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (subOnePowNatDegreeSub 𝒜 j * eval₂RenameMapInrDerivativeDef 𝒜 ^ (j : ℕ)) * X) τ

def sumMemRangeAevalEqNatDegree : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((aevalEqGtSubOneMul 𝒜 τ).natDegree + 1),
    (aevalEqGtSubOneMul 𝒜 τ).coeff k *
      (eval₂RenameMapInrDerivativeDef 𝒜 ^ 𝒜.W.natDegree) ^ ((aevalEqGtSubOneMul 𝒜 τ).natDegree - k)

private theorem field_sumMem_mul_pow {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * field3 c x (eval₂RenameMapInrDerivativeDef 𝒜) = 1) :
    field3 c x (sumMemRangeAevalEqNatDegree 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (aevalEqGtSubOneMul 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => field3 c x (subOnePowNatDegreeSub 𝒜 j * eval₂RenameMapInrDerivativeDef 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * field3 c x (eval₂RenameMapInrDerivativeDef 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [sumMemRangeAevalEqNatDegree, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, sum_mem_range_add2 _ _ _ _ hs, ← eval₂_eq_sum_range,
    aevalEqGtSubOneMul, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def prodEval₂RenameMapInrDef : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, eval₂RenameMapInr (𝒜.β f)

def renameMapMulEval₂RenameMapInrDerivativeDef : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  renameMapSome γ σ ν 𝒜.D * eval₂RenameMapInrDerivativeDef 𝒜 ^ natDegreeAddOne 𝒜 M * prodEval₂RenameMapInrDef 𝒜 * sumMemRangeAevalEqNatDegree 𝒜 τ

def absInlEqGtRenameMap (f : φ) :
    FinOptionFin 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => renameMapSome γ σ ν 𝒜.D * eval₂RenameMapInrDerivativeDef 𝒜 ^ (natDegreeAddOne 𝒜 M - (𝒜.W.natDegree - j)) *
      prodEval₂RenameMapInrDef 𝒜 * sumMemRangeAevalEqNatDegree 𝒜 τ * subOnePowNatDegreeSub 𝒜 j
  | .inr (.inl (some i, j)) => eval₂RenameMapInrDerivativeDef 𝒜 ^ (natDegreeAddOne 𝒜 M - j) * prodEval₂RenameMapInrDef 𝒜 *
      sumMemRangeAevalEqNatDegree 𝒜 τ * eval₂RenameMapInr (hasseDeriv j (𝒜.z f i)) * (-eval₂RenameMapInr 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => renameMapSome γ σ ν 𝒜.D * eval₂RenameMapInrDerivativeDef 𝒜 ^ (natDegreeAddOne 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, eval₂RenameMapInr (𝒜.β g)) * sumMemRangeAevalEqNatDegree 𝒜 τ *
      eval₂RenameMapInr (hasseDeriv j (𝒜.β f)) * (-eval₂RenameMapInr 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => renameMapSome γ σ ν 𝒜.D * eval₂RenameMapInrDerivativeDef 𝒜 ^ natDegreeAddOne 𝒜 M *
      prodEval₂RenameMapInrDef 𝒜 * (eval₂RenameMapInrDerivativeDef 𝒜 ^ 𝒜.W.natDegree) ^ (aevalEqGtSubOneMul 𝒜 τ).natDegree

def eqRenameMapEqAbsInlEq : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ Option ν) (FinOptionFin 𝒜.W.natDegree M ζ) φ where
  D := renameMapMulEval₂RenameMapInrDerivativeDef 𝒜 M τ
  W := X
  z f w := C (absInlEqGtRenameMap 𝒜 M τ f w)
  β f := C (eval₂RenameMapInrDerivativeDef 𝒜 ^ natDegreeAddOne 𝒜 M * prodEval₂RenameMapInrDef 𝒜 * sumMemRangeAevalEqNatDegree 𝒜 τ *
    eval₂RenameMapInr (𝒜.β f))
  monic := monic_X

theorem trivialEq_eqRename : TrivialEqValues 𝒜 M τ (eqRenameMapEqAbsInlEq 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (field3 c x (renameMapMulEval₂RenameMapInrDerivativeDef 𝒜 M τ)) := hD
    simp only [renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow] at hD'
    have x2 := isUnit_of_mul_isUnit_left hD'
    have x3 := isUnit_of_mul_isUnit_left x2
    have hb := isUnit_of_mul_isUnit_right x2
    have hw := (isUnit_pow_iff (by unfold natDegreeAddOne; omega : natDegreeAddOne 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right x3)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have h8 (a) : (a.map (field3 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        field3 c x (eval₂RenameMapInr a) := (field_eval₂RenameMapInr_eq_map c x a).symm
    have hχ (q) :
        field3 c (x ∘ Sum.map id some) q = field3 c x (renameMapSome γ σ ν q) :=
      (field_renameMap_eq_field_comp_map_some c x q).symm
    refine ⟨u, by rw [derivative_map, h8]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left x3, fun f => ?_⟩
    have hsplit : field3 c x (prodEval₂RenameMapInrDef 𝒜) =
        field3 c x (∏ g ∈ Finset.univ.erase f, eval₂RenameMapInr (𝒜.β g)) *
          field3 c x (eval₂RenameMapInr (𝒜.β f)) := by
      rw [prodEval₂RenameMapInrDef, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (field3 c x (eval₂RenameMapInr (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [h8]; exact hbf, fun β hβ => ?_, fun Z eqGt5 => ?_⟩
    · have h : field3 c x (renameMapMulEval₂RenameMapInrDerivativeDef 𝒜 M τ) * β = field3 c x
          (eval₂RenameMapInrDerivativeDef 𝒜 ^ natDegreeAddOne 𝒜 M * prodEval₂RenameMapInrDef 𝒜 * sumMemRangeAevalEqNatDegree 𝒜 τ *
            eval₂RenameMapInr (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow] at h
      rw [hχ, h8]
      exact mul_eq6 hD' h
    have h (w) : field3 c x (renameMapMulEval₂RenameMapInrDerivativeDef 𝒜 M τ) * Z w =
        field3 c x (absInlEqGtRenameMap 𝒜 M τ f w) := (eqGt5 w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = field3 c x (subOnePowNatDegreeSub 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [absInlEqGtRenameMap, renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow] at hj
      exact eq_mul_pow (by unfold natDegreeAddOne; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, h8, subOnePowNatDegreeSub, map_mul, map_pow, map_neg, map_one]
      exact mul_pow_sub_one (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [absInlEqGtRenameMap, renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, h8, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mul_eq_mul_pow (by unfold natDegreeAddOne; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [absInlEqGtRenameMap, renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, h8]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mul_eq_mul_pow2 (by unfold natDegreeAddOne; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [absInlEqGtRenameMap, renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          field3 c x (sumMemRangeAevalEqNatDegree 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (aevalEqGtSubOneMul 𝒜 τ).natDegree := by
        rw [field_sumMem_mul_pow 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact mul_pow_eq_mul hu (by omega)
      rw [hτ]
      exact mul_pow_mul_eq hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change field3 c x (renameMapMulEval₂RenameMapInrDerivativeDef 𝒜 M τ) ≠ 0
    have hw : field3 c x (eval₂RenameMapInrDerivativeDef 𝒜) ≠ 0 := by
      rwa [eval₂RenameMapInrDerivativeDef, field_eval₂RenameMapInr_eq_map, ← derivative_map]
    have h9 : field3 c x (eval₂RenameMapInr 𝒜.W) = 0 := by rwa [field_eval₂RenameMapInr_eq_map]
    set u := (field3 c x (eval₂RenameMapInrDerivativeDef 𝒜))⁻¹
    have hu : u * field3 c x (eval₂RenameMapInrDerivativeDef 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        field3 c x (subOnePowNatDegreeSub 𝒜 j * eval₂RenameMapInrDerivativeDef 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have x4 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * field3 c x (eval₂RenameMapInrDerivativeDef          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : eval₂RenameMapInr (derivative 𝒜.W) = eval₂RenameMapInrDerivativeDef 𝒜 := rfl
        simp only [subOnePowNatDegreeSub, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(field3 c x (eval₂RenameMapInrDerivativeDef 𝒜) * field3       c x (eval₂RenameMapInrDerivativeDef 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [subOnePowNatDegreeSub, map_mul, map_pow, h9,   zero_pow h1, mul_zero, zero_mul]
    have ht : field3 c x (sumMemRangeAevalEqNatDegree 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := field_sumMem_mul_pow 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : field3 c x (prodEval₂RenameMapInrDef 𝒜) ≠ 0 := by
      rw [prodEval₂RenameMapInrDef, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [field_eval₂RenameMapInr_eq_map]; exact hβ f
    have hd : field3 c x (renameMapSome γ σ ν 𝒜.D) ≠ 0 := by
      rwa [field_renameMap_eq_field_comp_map_some]
    simp only [renameMapMulEval₂RenameMapInrDerivativeDef, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem trivialEq {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, TrivialEqValues 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨eqRenameMapEqAbsInlEq 𝒜 M τ, trivialEq_eqRename 𝒜 M τ⟩

end ExplicitBounds2.NSCommRingFin
