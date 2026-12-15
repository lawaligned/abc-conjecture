import Arithmetic.ExplicitBounds.SubspaceTheorem.OneVariableDef
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime14
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def eqEq2 (Φ : NSAux32.RFiltration S) : NSAux32.RFiltration (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem monotone_eqEq2 {Φ : NSAux32.RFiltration S} (hm : Monotone Φ.F) : Monotone (eqEq2 (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem leCoeff_map_ringHom {p : ℕ} [Fact p.Prime] {Φ : NSAux32.RFiltration S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : NSAux32.LeCoeffMemMulPow Φ γ m a) : NSAux32.LeCoeffMemMulPow (eqEq2 (σ := σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem wdeg_one_mapDomain_oneVariable {N m : ℕ} (j₁ j₂ : Fin N) (I : Mon fun _ : Fin 2 => m +
    1) :
    wdeg p 1 (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) = wdeg p 1 I := by
  unfold wdeg
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem wtLE_le_wtLE {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : wtLE p dep K 1 γ ≤ wtLE p dep K 1 γ' :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

private theorem wtLE_mul_wtLE_le_wtLE {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    wtLE p dep K 1 γ * wtLE p dep K 1 γ' ≤ wtLE p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_wtLE_dep_add ha hb

private theorem aeval_isHomogeneous {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have h6 : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, h6] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section Sec156
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem eq_gt_inclOf_eq_gt {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : WittPt p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (inclOf p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [inclOf, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (genPt p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : ι
      => m + 1) := by
    simp [genPt]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (eq_one_coeff_one (K := K) u _)

private theorem mul_coeff_eq_mul {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end Sec156

def FactPrimeAdd : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : Alg K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ wtEq p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ inclOf p _ K h ∈ spanAbsExistsMonDep p (4 * m + 3) Q

theorem factPrime108 (f3 : FactPrimeAdd) (hC : FactPrimeFieldInfiniteFintype) (hR : FactPrimeField2) (hE :
    FactPrimeFieldCommRingAlgebra) (hI :
    FactPrimeFieldFinNe) : FactPrimeFieldCharPInfinite := by
  intro p _ K _ _ _ ι _ _ N m x2 y hN hy hp P₀ γ hP0 x3 hγ x4 hNN j₁ j₂ hj
  have h8 : Monotone (eq59 p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := NSEq30.monotone17
  obtain ⟨huni, x5, h9, x6⟩ := hR p K ι N m y hN hy
  choose! c h10 h11 hc0 using fun j (h : j ≠ j₁) => x6 j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := subOnePowMulDet p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set x7 := sumMemRangeTeichmullerCoeff p (m + 1) ξ with h14
  let s : Fin N → WittVector p (MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg K fun _ : ι => m +
      1)) :=
    genPt p (fun _ : Fin N => m + 1) (Alg K fun _ : ι => m + 1)
  let x8 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let h15 : WittVector p (Alg K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg K fun _ : ι =>
      m + 1)) :=
    fun b => h15 (c j₂ b) + ∑ j ∈ x8, h15 x7 * s j * h15 (c j b)
  let z := sumMulMap p K (VarT fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = h15 (∑ b, c j₂ b * genPt p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ x8, h15 x7 * s j * h15 (∑ b, c j b * genPt p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, sumMulMap, a, h15, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have h16 : ∀ j ∈ x8, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have h17 : z j₂ = h15 ξ := by
    rw [hz, h11 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j h18 => ?_, add_zero]
    rw [h11 j (h16 j h18).1 j₂ hj.symm, if_neg (Ne.symm (h16 j h18).2), map_zero, mul_zero]
  have h19 : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = h15 (ξ * x7) * s i := by
    intro i hi1 x9
    rw [hz, h11 j₂ hj.symm i hi1, if_neg x9, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [h11 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j h18 hji
      rw [h11 j (h16 j h18).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro x10
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, x9⟩) x10
  have hs : ∀ v : VarT (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, genPt, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have h20 : ∀ v : VarT (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [h19 _ h1 h2]
    simp only [h15]
    rw [mul_coeff_eq_mul (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (factPrime122 p _ (m + 1) ξ j hj)
  have h22 : ∀ x, WittVector.map constantCoeff (h15 x) = x := by
    intro x
    ext n
    simp [h15, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, genPt, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := Alg K fun _ : ι => m + 1) _
    · exact map_zero _
  have h24 : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * genPt p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, h22, map_sum]
    simp only [map_mul, h22, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h25 := x5 j₁
  have h26 : t ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using h25 0 (Nat.zero_le _)
  have h27 : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m x7 := by
    rw [h14, sumMemRangeTeichmullerCoeff]
    refine NSAux32.LeCoeffMemMulPow.aux16 fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (p := p) (m := m) h26).pow (m + 1 - 1 - i)
    have hsub : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact h25.add (NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller h26).sub6
    have h2 := hsub.sub6.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).aux409 (by rw [← add_mul, ← Nat.cast_add, e])
  have h28 : ∀ j, NSAux32.LeCoeffMemMulPow (eqEq2 (σ := VarT fun _ : Fin N => m + 1)
      (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : VarT fun _ : Fin N => m + 1) (β : Mon fun _ : Fin N => m + 1),
        (X v : MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg K fun _ : ι => m + 1)).coeff β ∈
          (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, genPt, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, NSAux32.LeCoeffMemMulPow (eqEq2 (σ := VarT fun _ : Fin N => m + 1)
      (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := monotone_eqEq2 (σ := VarT fun _ : Fin N => m + 1) h8
    refine NSAux32.LeCoeffMemMulPow.add ?_ (NSAux32.LeCoeffMemMulPow.aux16 fun j h18 => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (leCoeff_map_ringHom (h10 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((leCoeff_map_ringHom h27).mul (h28 j)).mul (leCoeff_map_ringHom (h10 j (h16 j h18).1 b))).aux409 (by
        push_cast; ring)
  obtain ⟨x11, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, x12, x13, hPb⟩ := hex hP0
  set w := weightOneEqVariable m j₁ j₂ p b₀ with hw
  set x14 := coeffTwoDef m j₁ j₂ K b₀ P₀ with h29
  let u : Fin 2 → WittVector p (Alg K fun _ : ι => m + 1) := ![∑ b, c j₂ b * genPt p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : Mon fun _ : Fin 2 => m + 1, wdeg p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ x14) ∈
        x4 * wtLE p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (Alg K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ x12 x13 u t z (by
        simpa [u] using h24)
      (by simpa [u, h15] using h17) h20 I₂
    rw [← hw, ← h29] at key
    rw [← key]
    refine hC p K ι N m y _ γ x4 ?_ ?_ (VarT fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := mem_wtEq_dep_sub (ω := 1) (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I₂) x3
      refine mem_wtLE_dep_iff.2 fun a' ha' => ?_
      rw [mem_wtEq_dep_iff.1 h1 a' ha']
      have := zero_le36 (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (oneVariableDef m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [wdeg_one_mapDomain_oneVariable]; exact hI₂)
  have hγ' := x11 b₀ γ x12 x3
  rw [← hw, ← h29] at hγ'
  have h30 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := h30.ne'
  have h33 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← mem_wtEq_dep_iff.1 hγ' a' ha']
    exact zero_le36 (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, x15, hδ₀, x16⟩ :=
    f3 m x2 p ((Nat.le_add_right _ _).trans_lt hp) K x14 _ hPb hγ' (by linarith)
  have hgr := mem_span_abs_exists hγ' (inclOf_dep_mem_wtEq (fun _ => Nat.le_add_left 1 m) x15) x16
  have hu : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show NSAux32.LeCoeffMemMulPow _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * genPt p (fun _ : ι => m + 1) K (y b j₁))
      exact NSAux32.LeCoeffMemMulPow.aux16 fun b _ => ((h10 j₂ hj.symm b).mul (huni _)).aux409
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show NSAux32.LeCoeffMemMulPow _ ((N : ℕ) : ℤ) m ξ
      exact h25.mono h8 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have h34 : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (inclOf p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      x4 * wtLE p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : Mon fun _ : Fin 2 => m + 1, wdeg p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ wtLE p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I x14 * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (x4 * wtLE p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ x14 * A) ∈
        x4 * wtLE p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ wtLE p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (wtLE_mul_wtLE_le_wtLE _ _ hb)) h3
    exact hsub hgr
  have h35 : ev K (fun _ : Fin 2 => m + 1) u (inclOf p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j₂), inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y
          j₁)] h₀ := by
    rw [eq_gt_inclOf_eq_gt]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * genPt p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j₂)
      rw [hc0 j₂ hj.symm, h9 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j₁)
      rw [h9 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have h36 := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with x17
  have h37 : w ≤ x2 * p ^ m := by
    have h38 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h30 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ x2 := by linarith
    rw [div_le_iff₀ h38] at h1
    exact_mod_cast h1
  have h39 : (m + 1) * w ≤ (m + 1) * (x2 * p ^ m) := Nat.mul_le_mul_left _ h37
  have h40 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * x2 := by
    have e : p ^ m * ((m + 1) * x2 + 1) = (m + 1) * (x2 * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * x2 + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm h36
      generalize p ^ m * E = x18 at hdm ⊢
      generalize (m + 1) * (x2 * p ^ m) = Y at h39 ⊢
      generalize (m + 1) * w = X at hdm h39
      generalize p ^ m = P at hdm h36 hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm h36
      generalize p ^ m * E = x18 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm h36 hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm h36
      generalize p ^ m * E = x18 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm h36 hP ⊢
      omega
  obtain ⟨h40, h41, h42⟩ := h40
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aeval_isHomogeneous x15 _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold addMulAddPowMul
    generalize (x2 + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * x2 = normMulNorm2 at h42 ⊢
    omega
  · have h43 : ∀ H : MvPolynomial (Fin 2) K, inclOf p (fun _ : ι => m + 1) K (aeval ![subOnePow2 K y j₁, subOnePow2
      K y j₂] H) =
        aeval ![inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j₁), inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have h44 : aeval ![inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j₁), inclOf p (fun _ : ι => m + 1) K (subOnePow2
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j₂), inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [h43, map_mul, map_pow, aeval_X, h44, ← h35]
    simp only [Matrix.cons_val_zero]
    rw [h9 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel h40, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have h45 : t ^ r ∈ wtLE p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := NSEq30.mem_wtLE_dep_indWt_mul_div_pow (fun _ => le_rfl) h26
      rw [NSEq30.indWt_univ_finset_eq_one, Int.cast_natCast] at h1
      exact pow_mem_wtLE_dep h1 _
    have h6 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (mulAddOneMulAdd N m x2 : ℝ) := by
      have h38 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h30 m
      have h46 : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one h38]
          exact_mod_cast h41.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have h47 : (m + 1) * (N - 1) * x2 + N * addMulAddPowMul m x2 + (N -
          1) ≤ mulAddOneMulAdd N m x2 := by
        unfold mulAddOneMulAdd
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have h48 : (m + 1) * (N - 1) * x2 ≤ 4 * N * (m + 1) * x2 := Nat.mul_le_mul_right _ h2
        have h7 : N * addMulAddPowMul m x2 ≤ 4 * N * (m +
            1) * addMulAddPowMul m x2 := Nat.mul_le_mul_right _ h3
        have h49 : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (addMulAddPowMul m x2 + x2 + 1) =
            4 * N * (m + 1) * addMulAddPowMul m x2 + 4 * N * (m + 1) * x2 + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have h50 : ((((m + 1) * (N - 1) * x2 + N * addMulAddPowMul m x2 + (N - 1) : ℕ)) :
          ℝ) ≤ mulAddOneMulAdd N m x2 := by
        exact_mod_cast h47
      have h51 : (δ₀ : ℝ) ≤ addMulAddPowMul m x2 := by
        have : δ₀ ≤ addMulAddPowMul m x2 := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have h52 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * x2 :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have h53 : (N : ℝ) * δ₀ ≤ N * addMulAddPowMul m x2 := mul_le_mul_of_nonneg_left h51 (by
          positivity)
      push_cast at h50 h52 ⊢
      linarith
    have hle : x4 * (wtLE p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        wtLE p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        x4 * wtLE p (fun _ : ι => m + 1) K 1 (mulAddOneMulAdd N m x2 : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((wtLE_mul_wtLE_le_wtLE _ _).trans
          (wtLE_le_wtLE h6)) hb)
    have h4 := Submodule.mul_mem_mul h34 h45
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (inclOf p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (inclOf p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end ExplicitBounds2.SubspaceTheorem2
