import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeFieldFintypeImp
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def fn96 (f : ι → ℤ) (v : VarT dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem weight_sub_eq_sub (f : ι → ℤ) (a : Mon dep) :
    Finsupp.weight (fn96 p (-f)) a = -Finsupp.weight (fn96 p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, fn96, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem weight_eq_gt_mem [DecidableEq ι] (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fn96 p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (pdeg p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [pdeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pdeg, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [pdeg, fn96, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem wdeg_one_eq_div_pow_mul_weight [Fact p.Prime] {n : ℕ} (a : Mon fun _ : ι => n) :
    wdeg p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (fn96 p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb => rw [wdeg_add_eq_wdeg_add_wdeg, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [wdeg, Finsupp.weight_single, Pi.one_apply, one_mul, varWt, fn96, nsmul_eq_mul]
    push_cast
    ring

private theorem one_eq_zero [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : Mon
    dep}
    (ha : Finsupp.weight (fn96 p f) a ≤ 0) {v : VarT dep} (fn94 : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 fn94)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (fn96 p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • fn96 p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) fn94
    simpa [nsmul_eq_mul, fn96] using this
  by_contra h6
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm h6)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem leCoeff_eqCarrier_dep_eq_dep_genPt_dep [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 (dep := dep) p f)) (f l) m (genPt p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (genPt p dep K l).coeff j = X (⟨(l, j), hj⟩ : VarT dep) := dite_eq_left hj
    rw [h]
    exact NSAux32.mem_eqCarrier (R := K) (fn96 p f) _
  · have h0 : (genPt p dep K l).coeff j = 0 := by simp [genPt, hj]
    rw [h0]
    exact zero_mem _

private theorem leCoeff_eqCarrier_dep_eq [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 (dep := dep) p f)) 0 m (WittVector.map (C : K →+* Alg K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact NSAux32.mem_eqCarrier_zero3 _ _

private theorem weight_eq_mul_pow [Fact p.Prime] {x : WittVector p (Alg K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 p f)) γ m x)
    {γ' : ℤ} (h₂ : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : Mon dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (fn96 p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 (h₁ j hj) a ha
  have e₂ := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 (h₂ j hj) a ha
  rw [weight_sub_eq_sub] at e₂
  linarith

private theorem leCoeff_mul_sub_one [Fact p.Prime] {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : NSAux32.LeCoeffMemMulPow Φ s m y) (n : ℕ) :
    NSAux32.LeCoeffMemMulPow Φ (s * ((n - 1 : ℕ) : ℤ)) m (sumMemRangeTeichmullerCoeff p n y) := by
  have ht : NSAux32.LeCoeffMemMulPow Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (by simpa using hy 0 (Nat.zero_le m))
  have fn94 : NSAux32.LeCoeffMemMulPow Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.sub6
  unfold sumMemRangeTeichmullerCoeff
  refine NSAux32.LeCoeffMemMulPow.aux16 fun i hi => ((ht.pow _).mul (fn94.pow _)).aux409 ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem leCoeff_eqCarrier_sum_map [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 p f)) γ m
      (∑ b, WittVector.map (C : K →+* Alg K fun _ : ι => n) (c b) * genPt p (fun _ : ι => n) K (l b)) :=
  NSAux32.LeCoeffMemMulPow.aux16 fun b _ =>
    ((leCoeff_eqCarrier_dep_eq f (c b) m).mul (leCoeff_eqCarrier_dep_eq_dep_genPt_dep f (l b) m)).aux409 (by
        rw [hf, zero_add])

theorem factPrime15 : FactPrimeFieldFintypeImp := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v fn94
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := leCoeff_eqCarrier_sum_map (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
    rw [zero_mul] at hw
    have h0 := one_eq_zero hg hw fn94
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := leCoeff_eqCarrier_sum_map (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := leCoeff_eqCarrier_sum_map (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := weight_eq_mul_pow h₁ h₂ rfl le_rfl ha
    rw [wdeg_one_eq_div_pow_mul_weight, hw]
    push_cast
    ring

private theorem leCoeff_eqCarrier_zero_mul [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 p f)) (f 0 * m + f i.succ) m (sumMemAddOne p K m N i) :=
  ((leCoeff_mul_sub_one (leCoeff_eqCarrier_dep_eq_dep_genPt_dep (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (leCoeff_eqCarrier_dep_eq_dep_genPt_dep f i.succ m)).aux409 (by simp)

theorem factPrime13 : FactPrimeField19 := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (pdeg p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := leCoeff_eqCarrier_zero_mul (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := leCoeff_eqCarrier_zero_mul (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := weight_eq_mul_pow h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [weight_eq_gt_mem, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem leCoeff_eqCarrier_genPt_eq [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (fn96 p f)) (f u) m
      (genPt p (fun _ : ι => n) K u - genPt p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* Alg K fun _ : ι => n) (c k) * genPt p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (leCoeff_eqCarrier_dep_eq_dep_genPt_dep f u m).add (NSAux32.LeCoeffMemMulPow.sub6 (((leCoeff_eqCarrier_dep_eq_dep_genPt_dep f e m).mul
    (leCoeff_eqCarrier_sum_map (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).aux409 (by ring)))

theorem factPrime10 : FactPrimeFieldDecidableEqFin := by
  intro p _ K _ ι _ n N c u e y h6 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (pdeg p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := leCoeff_eqCarrier_genPt_eq (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := leCoeff_eqCarrier_genPt_eq (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← weight_eq_gt_mem]
    exact weight_eq_mul_pow h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v fn94 => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have h8 : u ∈ A := Finset.mem_insert_self _ _
    have h9 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := leCoeff_eqCarrier_genPt_eq (n := n) c u e y g
      (fun k => by simp only [g, if_pos h8, if_pos h9, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
    simp only [g, if_pos h8, zero_mul] at hw
    have h0 := one_eq_zero hg hw fn94
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair h6, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨h6.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end ExplicitBounds2.SubspaceTheorem2
