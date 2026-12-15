import Arithmetic.ExplicitBounds.SubspaceTheorem.OneVariableDef

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : NSAux32.RFiltration S} {m : ℕ}

private theorem leCoeff_mem_prod_mem {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, NSAux32.LeCoeffMemMulPow Φ γ m (c i)) : NSAux32.LeCoeffMemMulPow Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact NSAux32.LeCoeffMemMulPow.one_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).aux409 (by push_cast; ring)

private theorem leCoeff_card_mul_det {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, NSAux32.LeCoeffMemMulPow Φ γ m (M i j)) : NSAux32.LeCoeffMemMulPow Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine NSAux32.LeCoeffMemMulPow.aux16 fun σ _ => ?_
  have hp := leCoeff_mem_prod_mem (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.sub6

private theorem leCoeff_zero_sub_one (k : ℕ) : NSAux32.LeCoeffMemMulPow Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((NSAux32.LeCoeffMemMulPow.one_one (p := p) (Φ := Φ) (m := m)).sub6.pow k).aux409 (by simp)
end Weight

section Sec80
variable {N : ℕ}

private theorem injective_oneLt (j : Fin N) : Function.Injective (oneLtOne j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [oneLtOne] at h'
  ext
  split_ifs at h' <;> omega

private theorem oneLt_eq {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), oneLtOne j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [oneLtOne]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [oneLtOne]
    split_ifs <;> omega

private theorem oneLt_eq_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    oneLtOne j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [oneLtOne, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end Sec80

private theorem sum_mul_sub_one {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) =
      0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ
      i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section FinMulTheorem
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem leCoeff_eq_gt_add_one_add_one (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (genPt p (fun _ : ι => m + 1) K l) :=
  (leCoeff_dep_mem_pow (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).aux409
    (by simp)

omit [Fact p.Prime] in
private theorem monotone17 : Monotone (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  NSAux32.monotone_eqCarrier4 _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem genPt_coeff_zero_eq (l : ι) :
    (genPt p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : ι => m + 1) := by
  simp [genPt]
  rfl

private theorem leCoeff_eq_gt_add {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (subOnePowMulDet p K m y j) :=
  ((leCoeff_zero_sub_one (j : ℕ)).mul (leCoeff_card_mul_det _ fun _ _ => leCoeff_eq_gt_add_one_add_one p K m _)).aux409 (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem subOne_coeff_zero_eq {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (subOnePowMulDet p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (genPt p (fun _ : ι => m + 1) K (y b (oneLtOne j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, subOnePowMulDet, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem inclOf_eq_gt_add_one_subOne_eq [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j) = (subOnePowMulDet p K m y j).coeff 0 ^ p ^ m := by
  rw [subOne_coeff_zero_eq, ← iterateFrobenius_def (p := p)]
  simp only [subOnePow2, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [inclOf, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_genPt_eq_gt {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (genPt p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (subOnePowMulDet p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_mul_sub_one (fun b i => (genPt p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [subOne_coeff_zero_eq]
  simp only [oneLt_eq_succAbove]

omit [Fintype ι] [DecidableEq ι] in
private theorem subOne_coeff_zero_ne {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (subOnePowMulDet p K m y j).coeff 0 ≠ 0 := by
  rw [subOne_coeff_zero_eq]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → VarT fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (oneLtOne j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (oneLtOne j i) = y b' (oneLtOne j i') :=
      congrArg (fun v : VarT fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, oneLtOne j i) : Fin (N - 1) × Fin N) = (b', oneLtOne j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, injective_oneLt j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (genPt p (fun _ : ι => m + 1) K (y b (oneLtOne j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, genPt_coeff_zero_eq] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem wittVector_alg_eq_gt {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (Alg K fun _ : ι => m + 1),
      (∀ b, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * genPt p (fun _ : ι => m + 1) K (y b i) =
        if i = j then subOnePowMulDet p K m y j₁ else 0) ∧
      (∑ b, c b * genPt p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(subOnePowMulDet p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := oneLt_eq hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (Alg K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => genPt p (fun _ : ι => m + 1) K (y b (oneLtOne j₁ i))
  have h6 : subOnePowMulDet p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have h8 : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * genPt p (fun _ : ι => m + 1) K (y b i) =
        if i = j then subOnePowMulDet p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := oneLt_eq hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, h6, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (injective_oneLt j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, h8, ?_⟩
  · refine ((leCoeff_zero_sub_one (j₁ : ℕ)).mul ?_).aux409 (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (leCoeff_card_mul_det (γ := 1) _ fun r s => ?_).aux409 (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact NSAux32.LeCoeffMemMulPow.one_one.mono (monotone17 p K m) zero_le_one
      · exact NSAux32.LeCoeffMemMulPow.trivObj
    · exact leCoeff_eq_gt_add_one_add_one p K m _
  · have indicMulIndic : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (genPt p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (subOnePowMulDet p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (h8 i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * genPt p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (genPt p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (genPt p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (subOnePowMulDet p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, sum_genPt_eq_gt p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [indicMulIndic i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      indicMulIndic j hj, if_pos rfl] at key
    have e : (subOnePowMulDet p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * genPt p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (subOnePowMulDet p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (subOne_coeff_zero_ne p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end FinMulTheorem

theorem factPrime111 : FactPrimeField2 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨leCoeff_eq_gt_add_one_add_one p K m, leCoeff_eq_gt_add p K m y, inclOf_eq_gt_add_one_subOne_eq p K m y,
    fun _ _ hj => wittVector_alg_eq_gt p K m y hy hj⟩

end ExplicitBounds2.SubspaceTheorem2
