import Arithmetic.ExplicitBounds.SubspaceTheorem.LeCoeffEqGtAddOneAddOne

section
noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
section Sec49
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem eq_gt_add_one_mem_wtLE_eq {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittPt p ι (Alg K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : Alg K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ wtLE p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ wtLE p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (eq59 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : VarT (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine NSAux32.RFiltration.aeval_mem3 _ NSEq30.monotone17 (fun c' => NSEq30.algebraMap_alg_dep_mem c')
      (fun v : VarT (fun _ : ι => m + 1) => (c : ℤ) * (oneMemPow p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (oneMemPow p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [oneMemPow]
      rw [hw]
      exact h
    · have h1 := weight_oneMem_mul_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
        le_rfl) Finset.univ a
      simp only [NSEq30.indWt_univ_finset_eq_one] at h1
      have h2 : wdeg p 1 a ≤ γ := mem_wtLE_dep_iff.1 hQ a ha
      have h3 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have h9 : Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => (c : ℤ) * (oneMemPow p (m + 1)
          Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [h9]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_wtLE_eq_gt_add_one2 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p :
         ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end Sec49

section Sec61
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_add_one_map2 {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin
    N → ℕ)
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : WittPt p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Alg K (fun _ : Fin (N + 1) => m +
            1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) :
              Alg K (fun _ : Fin N => m + 1) →+* Alg K (fun _ : Fin (N + 1) => m + 1))
            (sumMapRingHomAlgFin p K m N fn221 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (fn221 j k) * (z 0 ^ e k * z
          k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Alg K (fun _ : Fin (N + 1) => m + 1)
          →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) :
            Alg K (fun _ : Fin N => m + 1) →+* Alg K (fun _ : Fin (N + 1) => m + 1))
          (genPt p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z
              k.succ) := by
    intro k
    rw [truncate_map_eq_truncate_map _ (truncate_map_eq_gt_alg_eq_gt2 (m + 1) (genPtFinAdd p K m N e) k)]
    simp only [genPtFinAdd, map_mul, map_pow, truncate_map_eq_gt_alg_eq_gt2]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Alg K (fun _ : Fin (N + 1) =>
      m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) :
            Alg K (fun _ : Fin N => m + 1) →+* Alg K (fun _ : Fin (N + 1) => m + 1))
          (sumMapRingHomAlgFin p K m N fn221 j)) =
      ∑ k, WittVector.map (algebraMap K S) (fn221 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Alg K (fun _ : Fin (N + 1) => m + 1)
            →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) :
              Alg K (fun _ : Fin N => m + 1) →+* Alg K (fun _ : Fin (N + 1) => m + 1))
            (genPt p (fun _ : Fin N => m + 1) K k)) := by
    simp only [sumMapRingHomAlgFin, map_sum, map_mul, map_alg_ringHom_map_ringHom_alg_eq2, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem leCoeff_fin_add_one {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (WittPt.map (ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) :
          Alg K (fun _ : Fin N => m + 1) →+* Alg K (fun _ : Fin (N + 1) => m + 1)) (sumMapRingHomAlgFin p K m N
                    fn221) l) := by
  show NSAux32.LeCoeffMemMulPow _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine NSAux32.LeCoeffMemMulPow.aux16 fun k _ => ?_
  rw [map_mul, map_alg_ringHom_map_ringHom_alg_eq2, MvPolynomial.algebraMap_eq]
  refine (NSAux32.LeCoeffMemMulPow.mul (leCoeff_map_ringHom _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) m (fn221 l k)) ?_).aux409 (zero_add _)
  refine leCoeff_map_eq_gt_add_one_alg _ (genPtFinAdd p K m N e) k ?_
  have h := ((leCoeff_eq_gt_add_one_add_one (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (leCoeff_eq_gt_add_one_add_one (p :=
      p) (K := K) m k.succ)
  refine (h.mono NSEq30.monotone17 ?_)
  have := he k
  push_cast
  omega
end Sec61

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem fin_eq_gt_add_one_genPt_fin {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ kappa5 N t)
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : Alg K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ wtLE p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K
        m N fn221) Q) ∈
      wtLE p (fun _ : Fin (N + 1) => m + 1) K 1 ((kappa5 N t + 1) * γ) := by
  rw [eq_map_ringHom (ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e)) (sumMapRingHomAlgFin p K m N fn221) Q]
  have h := eq_gt_add_one_mem_wtLE_eq _ (kappa5 N t + 1) (leCoeff_fin_add_one (kappa5 N t) e he fn221) hQ
  push_cast at h
  exact h

private theorem isUnit_map_det (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin
        d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (h6 i f)

theorem mapInv_coeff_zero_ne3 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin
        d) (f : Fin q) :
    (mapInvDef p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (ModP.Fbar p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnit_map_det p N q d σ B h6 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold mapInvDef at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem leCoeff_finSub_kappa5_fin (M : ℤ) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (k : Fin (N + 1)) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p)
        (kappa10 N q t + 1)
      Finset.univ) 1 (kappa10 N q t) (casesMotiveEq p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [casesMotiveEq, Fin.cases_zero]
    exact leCoeff_eq_gt_add_one_add_one _ _
  · simp only [casesMotiveEq, Fin.cases_succ]
    exact leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun b => leCoeff_eq_gt_add_one_add_one _ _

theorem casesMotive_coeff_mem_wtLE (M : ℤ) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < kappa10 N q
        t + 1) :
    (casesMotiveEq p N q d t M i g a k).coeff l ∈ wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10
        N q t + 1)
      (ModP.Fbar p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
  have h := coeff_mem_wtLE_eq_gt_add_one (c := 1) (leCoeff_finSub_kappa5_fin p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem sumMap_kappa10_add_one (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin
    N) {l : ℕ}
    (hl : l < kappa10 N q t + 1) :
    (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a j).coeff l ∈
      wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
  have h := coeff_mem_wtLE_eq_gt_add_one (c := 1)
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b => leCoeff_eq_gt_add_one_add_one (p := p) (K :=
        ModP.Fbar p) (ι := FinSubOne3 N q d (kappa5 N t) × Fin d) _ (FinSubOne3.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem sumMap_coeff_mem_wtEq_finSub_kappa5_fin (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (sumMapFbar4 p N q d t σ B M i g a j).coeff l ∈
      wtEq p (fun _ : FinSubOne2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) :=
  coeff_mem_wtEq_eq_gt_add_one
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k =>
      leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b => leCoeff_eq_gt_add_one_add_one (p := p) (K :=
          ModP.Fbar p) (ι := FinSubOne2 N q d (kappa5 N t) × Fin d) _ _)
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k =>
      leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b => leCoeff_eqCarrier_varT_eq_gt (p := p) (K :=
          ModP.Fbar p) (ι := FinSubOne2 N q d (kappa5 N t) × Fin d) _ _) hl

theorem mapFbar_coeff_mem_wtLE (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (mapFbarFin p N q d t σ B M i g a j).coeff l ∈
      wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1
        ((kappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : VarT fun _ : Fin N => kappa10 N q t + 1) ∈
      wtLE p (fun _ : Fin N => kappa10 N q t + 1) (ModP.Fbar p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^
              (kappa10 N q t + 1)) := by
    have h := NSAux32.mem_eqCarrier (R := ModP.Fbar p)
      (fun v : VarT (fun _ : Fin N => kappa10 N q t + 1) => (oneMemPow p (kappa10 N q t + 1) Finset.univ v :
          ℤ)) ⟨(j, l), hl⟩
    have hw : (oneMemPow (dep := fun _ : Fin N => kappa10 N q t + 1) p (kappa10 N q t + 1) Finset.univ ⟨(j, l),
        hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [oneMemPow]
    rw [hw] at h
    exact mem_wtLE_eq_gt_add_one2 (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := fin_eq_gt_add_one_genPt_fin p N t (kappa10 N q t) (fun k => (g.2 k : ℕ)) (fun k =>
      Nat.lt_succ_iff.mp (g.2 k).2)
    (mapInvDef p N q d σ B i g.1) hX
  have h2 := eq_gt_add_one_mem_wtLE_eq _ 1 (leCoeff_finSub_kappa5_fin p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (mapFbarFin p N q d t σ B M i g a j).coeff l =
      ev (ModP.Fbar p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (casesMotiveEq p N q d t M i g a)
        (ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1)
          (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1)
            (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i g.1)) (X ⟨(j, l),
                hl⟩))) := by
    have hx : ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1)
        (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i g.1) j).coeff l := eq_one_coeff_one _ _
    rw [hx]
    simp only [mapFbarFin, WittPt.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem sum_mul_eq_sum_mul_mul {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin
    N → A)
    (a4 a5 u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n →
             A) (j : Fin N)
    (hm : a4 * a5 = 1) (h8 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, a4 * a b * y' k b) +
      ∑ k, c k * a4 * ∑ b, a b * (a5 * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, a4 * a b * y' k b) +
      c k * a4 * ∑ b, a b * (a5 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (a4 * a b * y' k b)) +
        c k * a4 * (a b * (a5 * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l *
            y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, a4 * a b * y' k b) = ∑ b, c k * (u ^ e k * (a4 * a b * y' k
        b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * a4 * ∑ b, a b * (a5 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * a4 * (a b * (a5 * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, h8 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem eval₂MapComp_kappa10_add_one_inrInl_eq (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : FinImpFinAddOne N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1) (inrInlDef2 N q d t g k b, i) =
      (M : WittVector p (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
          1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p)
              fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) *
            genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
                    p) (FinSubOne3.y b l, i) -
        genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.u g,
                i) ^ (g.2 k : ℕ) *
          genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y'
                  g k b, i) := by
  simp only [eval₂MapComp2, absInlKappa13KappaMul, absInlEq28, inrInlDef2, sumFinMulDefFin, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_kappa10_add_one_mapFbar_eq_truncate (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (mapFbarFin p N q d t σ B M i g a j) =
      WittVector.truncate (kappa10 N q t + 1) (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg
          (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q
              d σ B i g.1 j k) *
        (genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) * WittVector.map (C : ModP.Fbar p
                  →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
                      t) × Fin d => kappa10 N q t + 1) (a b) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
                          Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b, i))) := by
  have h := truncate_add_one_map2 p (kappa10 N q t) N (fun k => (g.2 k : ℕ)) (mapInvDef p N q d σ B i
      g.1)
    (casesMotiveEq p N q d t M i g a) j
  have e1 : mapFbarFin p N q d t σ B M i g a j =
      WittVector.map (ev (ModP.Fbar p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (casesMotiveEq p N q
          d t M i g a) :
          Alg (ModP.Fbar p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) →+* Alg (ModP.Fbar
              p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (WittVector.map (ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1)
            (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N fun k => (g.2 k : ℕ)) :
            Alg (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1) →+* Alg (ModP.Fbar p) (fun _ :
                Fin (N + 1) => kappa10 N q t + 1))
          (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i g.1) j)) := by
    simp only [mapFbarFin, WittPt.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q
      d (kappa5 N t) × Fin d => kappa10 N q t + 1)) (mapInvDef p N q d σ B i g.1 j k) *
      (casesMotiveEq p N q d t M i g a 0 ^ (g.2 k : ℕ) * casesMotiveEq p N q d t M i g a
          k.succ) = ∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N
              q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d σ B i g.1 j k) *
        (genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) * WittVector.map (C : ModP.Fbar p
                  →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
                      t) × Fin d => kappa10 N q t + 1) (a b) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
                          Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b, i)) := by
    simp only [casesMotiveEq, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem truncate_kappa10_add_one2 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : FinImpFinAddOne N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j) =
      WittVector.truncate (kappa10 N q t + 1) (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg
          (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q
              d σ B i g.1 j k) * WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                  FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) *
        ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
            t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (Alg (ModP.Fbar p) fun _ :
                FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N
                  t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y b l, i) -
            genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
                    p) (FinSubOne3.u g, i) ^ (g.2 k : ℕ) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d =>
                        kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b, i))) := by
  have h9 : WittVector.truncate (kappa10 N q t + 1) (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j) =
      WittVector.truncate (kappa10 N q t + 1)
        (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
            t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d σ B i g.1 j k * inverseWittVectorFbarPowKappa5 p N t M) *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (a b) * eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N
                  q t + 1) (inrInlDef2 N q d t g k b, i)) := by
    simp only [mapFbarKappa5, sumMapFbar4, WittPt.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_alg_ringHom_map_ringHom_alg_eq2,
      MvPolynomial.algebraMap_eq, truncate_map_eq_gt_alg_eq_gt2]
  have h10 : (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d
      (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d σ B i g.1 j k * inverseWittVectorFbarPowKappa5 p N t M) *
      ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t)
          × Fin d => kappa10 N q t + 1) (a b) * eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t +
              1) (inrInlDef2 N q d t g k b, i)) = ∑ k, WittVector.map (C : ModP.Fbar p →+* Alg
                  (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
                      t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d σ B i g.1 j
                          k) * WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                              FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) *
        ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
            t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (Alg (ModP.Fbar p) fun _ :
                FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N
                  t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y b l, i) -
            genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
                    p) (FinSubOne3.u g, i) ^ (g.2 k : ℕ) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d =>
                        kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b, i)) := by
    simp only [map_mul, eval₂MapComp_kappa10_add_one_inrInl_eq]
  rw [h9, h10]

theorem truncate_kappa10_add_one (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (h6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : FinImpFinAddOne N q
        (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (sumMapFbar3 p N q d t (kappa10 N q t + 1) i a j) =
      WittVector.truncate (kappa10 N q t + 1)
        ((mapFbarFin p N q d t σ B M i g a + mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) j) := by
  have h9 : (M : WittVector p (ModP.Fbar p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (ModP.Fbar p)).coeff 0 = (M : ModP.Fbar p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := ModP.Fbar p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (ModP.Fbar p) p M).1 h0)
  have hm : WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
      t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) * (M : WittVector p (Alg (ModP.Fbar p) fun _
          : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t = 1 := by
    have h1 : inverseWittVectorFbarPowKappa5 p N t M * (M : WittVector p (ModP.Fbar p)) ^ kappa5 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ h9).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _
        : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h8 : ∀ l, ∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q
      d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d σ B i g.1 j k) * WittVector.map (C :
          ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
              t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : mapInvDef p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_map_det p N q d σ B h6 i g.1)
    have h := congrArg (fun A => WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
        FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : sumMapFbar3 p N q d t (kappa10 N q t + 1) i a j = (∑ k, WittVector.map (C : ModP.Fbar p
      →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N
          q d σ B i g.1 j k) *
        (genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) * WittVector.map (C : ModP.Fbar p
                  →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
                      t) × Fin d => kappa10 N q t + 1) (a b) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
                          Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b, i))) + (∑ k,
                              WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                                  FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d
                                      σ B i g.1 j k) * WittVector.map (C : ModP.Fbar p →+* Alg
                                          (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
                                              t) × Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M) *
        ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
            t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (Alg (ModP.Fbar p) fun _ :
                FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N
                  t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y b l, i) -
            genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
                    p) (FinSubOne3.u g, i) ^ (g.2 k : ℕ) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d =>
                        kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b, i))) := by
    simp only [sumMapFbar3]
    exact sum_mul_eq_sum_mul_mul (fun k => WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _
        : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (mapInvDef p N q d σ B i g.1 j k)) (fun k
            l => WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d
                (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) ×
          Fin d => kappa10 N q t + 1) (inverseWittVectorFbarPowKappa5 p N t M)) ((M : WittVector p (Alg (ModP.Fbar p) fun _ :
              FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t) (genPt p (fun _ : FinSubOne3 N
                  q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.u g, i)) (fun k
                      => (g.2 k : ℕ))
      (fun b => WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
          N t) × Fin d => kappa10 N q t + 1) (a b)) (fun b l => genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
              Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y b l, i)) (fun k b => genPt p (fun _ :
                  FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (FinSubOne3.y' g k b,
                      i)) j hm h8
  rw [key, Pi.add_apply, map_add, map_add, truncate_kappa10_add_one_mapFbar_eq_truncate, truncate_kappa10_add_one2]

private theorem map_alg_ringHom_alg_sum_map_ringHom {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι →
    ℕ) (arg9 : ι' → ℕ)
    (z : WittPt p ι (Alg K arg9)) (c : κ → WittVector p K) (w : κ → WittVector p (Alg K dep)) :
    WittVector.map (ev K dep z : Alg K dep →+* Alg K arg9) (∑ b, WittVector.map (C : K →+* Alg K dep) (c
        b) * w b) =
      ∑ b, WittVector.map (C : K →+* Alg K arg9) (c b) * WittVector.map (ev K dep z : Alg K dep →+* Alg
          K arg9) (w b) := by
  simp only [map_sum, map_mul, map_alg_ringHom_map_ringHom_alg_eq2, MvPolynomial.algebraMap_eq]

private theorem leCoeff_finSub_kappa5_fin_eq_gt_kappa10 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : FinImpFinAddOne N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p)
        (kappa10 N q t + 1)
      Finset.univ) ((kappa5 N t + 1 : ℕ) : ℤ) (kappa10 N q t)
      (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1) (inrInlDef2 N q d t g k b, i)) := by
  rw [eval₂MapComp_kappa10_add_one_inrInl_eq, sub_eq_add_neg]
  have hM' : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (ModP.Fbar p)
      (kappa10 N q t + 1) Finset.univ) 0 (kappa10 N q t)
      (M : WittVector p (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
          1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : ModP.Fbar p →+* Alg (ModP.Fbar p)
      fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) M]
    exact leCoeff_map_ringHom _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _
  have h1 := (hM'.pow (kappa5 N t)).mul (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOne3 N
        q d (kappa5 N t) × Fin d) (kappa10 N q t) (FinSubOne3.y b l, i))
  have h2 := ((leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOne3 N q d (kappa5 N t) × Fin d)
      (kappa10 N q t) (FinSubOne3.u g, i)).pow (g.2 k : ℕ)).mul
    (leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOne3 N q d (kappa5 N t) × Fin d) (kappa10 N q t)
        (FinSubOne3.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ kappa5 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono NSEq30.monotone17 ?_).add (h2.mono NSEq30.monotone17 ?_).sub6
  · push_cast
    omega
  · push_cast
    omega

theorem mapFbar_coeff_mem_wtLE_finSub_kappa5_fin (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : FinImpFinAddOne N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) {l :
        ℕ}
    (hl : l < kappa10 N q t + 1) :
    (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j).coeff l ∈
      wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1
        ((kappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  have hz : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (ModP.Fbar p)
      (kappa10 N q t + 1) Finset.univ) ((kappa5 N t + 1 : ℕ) : ℤ) (kappa10 N q t)
      (mapFbarKappa5 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j) := by
    simp only [mapFbarKappa5, sumMapFbar4, WittPt.map, AlgHom.toRingHom_eq_coe, map_alg_ringHom_alg_sum_map_ringHom]
    exact leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k =>
      leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b =>
        leCoeff_map_eq_gt_add_one_alg _ _ _ (leCoeff_finSub_kappa5_fin_eq_gt_kappa10 p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g k b)
  have h := coeff_mem_wtLE_eq_gt_add_one hz hl
  push_cast at h
  exact h
end H1

end ExplicitBounds2.SubspaceTheorem2
