import Arithmetic.ExplicitBounds.SubspaceTheorem.ZeroSuccPosDefFinSub
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime12

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

variable {p : ℕ} [Fact p.Prime]
section struct4
variable {K : Type} [Field K]

theorem pdeg_eq_zero {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : Mon dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : pdeg p a l = 0 := by
  rw [pdeg, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v fn94 => by rw [if_neg (h v fn94), smul_zero]

theorem wdeg_le_mul_pow_add_one_div {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : Mon fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (h6 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e)
    (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y)
    (h1 : pdeg p a u + pdeg p a e = p ^ j)
    (h2 : pdeg p a u + ∑ k, pdeg p a (y k) = p ^ j) (ω : ι → ℝ) (h8 h9 : ℝ) (h10 : ∀ k, ω (y k) = h9)
    (hu : ω u ≤ h8) (he : ω e + h9 ≤ h8) : wdeg p ω a ≤ h8 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [wdeg_eq_sum_pdeg_div]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, pdeg p a l = 0 := fun l hl => pdeg_eq_zero fun v fn94 h11 => hl (by
    rcases hs v fn94 with h | h | ⟨k, hk⟩
    · rw [← h11, h]; exact Finset.mem_insert_self _ _
    · rw [← h11, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← h11, ← hk]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨h6, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have h14 : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert h14, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [h10]
  have hsum : (∑ k, (pdeg p a (y k) : ℝ)) = pdeg p a e := by
    have : ∑ k, pdeg p a (y k) = pdeg p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, h9 * ((pdeg p a (y k) : ℝ) * p / (p : ℝ) ^ n) =
      h9 * ((pdeg p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (pdeg p a u : ℝ) + pdeg p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h15 : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((pdeg p a u : ℝ) + pdeg p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [h15]
  have hU : (0 : ℝ) ≤ pdeg p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ pdeg p a e := Nat.cast_nonneg _
  have x2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have x3 := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((pdeg p a u : ℝ) * p / (p : ℝ) ^ n) =
      ω u * (pdeg p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((pdeg p a e : ℝ) * p / (p : ℝ) ^ n) =
      ω e * (pdeg p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have h16 : h9 * ((pdeg p a e : ℝ) * p / (p : ℝ) ^ n) =
      h9 * (pdeg p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, h16]
  nlinarith

theorem wdeg_eq_mul_zero_add_succ_mul {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ}
    {a : Mon fun _ : Fin (N + 1) => m + 1}
    (h0 : pdeg p a 0 = m * p ^ j) (hk : pdeg p a k.succ = p ^ j)
    (ho : ∀ k', k' ≠ k → pdeg p a k'.succ = 0) :
    wdeg p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [wdeg_eq_sum_pdeg_div, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp)
      (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem wdeg_eq_sum_mul_wdeg_indWt {n N : ℕ} (ω : Fin N → ℝ) (b : Mon fun _ : Fin N => n) :
    wdeg p ω b = ∑ k, ω k * wdeg p (indWt {k}) b := by
  rw [wdeg_eq_sum_pdeg_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wdeg_eq_sum_pdeg_div, Finset.sum_eq_single k (fun l _ hl => by simp [indWt, hl]) (by simp)]
  simp [indWt]

theorem alg_mem_wtLE {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : VarT dep) :
    (X v : Alg K dep) ∈ wtLE p dep K ω (ω v.1.1 * varWt p v) := by
  rw [X, mem_wtLE_dep_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, Finsupp.weight_single, one_smul]

theorem zero_succ_pos_varT_eq_gt_add_one {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : ι => m + 1) : Alg K fun _ : ι => m + 1) ^ k ∈
      wtLE p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine mem_wtLE_dep2 (le_of_eq ?_) (pow_mem_wtLE_dep (alg_mem_wtLE ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [varWt]
  field_simp
  ring

theorem inclOf_eq_gt_add_one_mem_wtLE2 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    inclOf p (fun _ : ι => m + 1) K (X l) ∈ wtLE p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [inclOf, aeval_X, genPt_eq_gt_add_one_coeff_zero]
  refine mem_wtLE_dep2 (le_of_eq ?_) (zero_succ_pos_varT_eq_gt_add_one m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end struct4

section le_le
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem casesMotive_coeff_mem_wtLE_fbar_cases_field (hL : FactPrimeFieldFintypeImp) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (ω : FinSubOneFinSub N q d × Fin d → ℝ) (field7 : ℝ) (wn : Fin N → ℝ) (h0 : ω (FinSubOneFinSub.f670928 ρ, i) = field7)
    (hn : ∀ k b, ω (FinSubOneFinSub.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < mulAddPowMul N q t + 1, (casesMotiveEqGtWittVector2 p N q d t i ρ a l).coeff j ∈
      wtLE p _ (ModP.Fbar p) ω ((Fin.cases field7 wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (FinSubOneFinSub.f670928 ρ, i)).coeff j =
        X ⟨((FinSubOneFinSub.f670928 ρ, i), j), hj⟩ := by
      simp only [genPt, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [casesMotiveEqGtWittVector2, Fin.cases_zero]
    rw [hc]
    refine mem_wtLE_dep2 (le_of_eq ?_) (alg_mem_wtLE ω _)
    simp only [varWt, h0]
  · simp only [casesMotiveEqGtWittVector2, Fin.cases_succ]
    refine mem_wtLE_dep_iff.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (ModP.Fbar p) _ (mulAddPowMul N q t + 1) (Fin (N - 1)) a
        (fun b => (FinSubOneFinSub.n ρ k b, i)) j hj a' ha'
    rw [wdeg_eq_mul_wdeg_one ω (wn k) a' (fun v
        fn94 => by obtain ⟨b, hb⟩ := hs v fn94; rw [← hb, hn]), hd]

theorem mapFbar_coeff_mem_wtLE_fbar_cases_zero (hL : FactPrimeFieldFintypeImp) (hR : FactPrimeFieldDecidableEqFin)
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (ω : FinSubOneFinSub N q d × Fin d → ℝ) (h8 h9 : ℝ) (hy : ∀ b j, ω (FinSubOneFinSub.y b j, i) = h9)
    (hu : ∀ k b, ω (FinSubOneFinSub.n ρ k b, i) ≤ h8) (he : ω (FinSubOneFinSub.f670928 ρ, i) + h9 ≤ h8) :
    ∀ l : Fin (N + 1), ∀ j < mulAddPowMul N q t + 1, (mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ a
        l).coeff j ∈
      wtLE p _ (ModP.Fbar p) ω ((Fin.cases 0 (fun _ => h8) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [mapFbarFinEq, casesMotiveEqGtWittVector, WittPt.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [mapFbarFinEq, WittPt.map, Fin.cases_succ, WittVector.map_coeff]
  refine dep_mem_wtLE2 ω (fun _ => h8)
    {x | ∃ b, x = ((.inl (ρ, k, b) : FinSubOne N q d), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [eval₂MapCompEqGt_mulAdd_add_one]
    refine mem_wtLE_dep_iff.2 fun a' ha' => ?_
    have h6 : ((FinSubOneFinSub.n ρ k b : FinSubOneFinSub N q d), i) ≠ (FinSubOneFinSub.f670928 ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((FinSubOneFinSub.y b j : FinSubOneFinSub N q d), i) ≠ (FinSubOneFinSub.n ρ k b, i) ∧
        ((FinSubOneFinSub.y b j : FinSubOneFinSub N q d), i) ≠ (FinSubOneFinSub.f670928 ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((FinSubOneFinSub.y b j : FinSubOneFinSub N q d), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (ModP.Fbar p) _ (mulAddPowMul N q t + 1) N (fun j => σ i (B (arg47 ρ) k j))
      (FinSubOneFinSub.n ρ k b, i) (FinSubOneFinSub.f670928 ρ, i) (fun j => (FinSubOneFinSub.y b j, i)) h6 hy' hinj j' hj' a' ha'
    exact wdeg_le_mul_pow_add_one_div _ _ _ h6 hy' hinj hs h1 h2 ω h8 h9 (fun j => hy b j) (hu k b) he
  · refine mem_wtLE_dep_iff.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (ModP.Fbar p) _ (mulAddPowMul N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : FinSubOne N q d), i)) j hj a' ha'
    rw [wdeg_eq_mul_wdeg_one (fun _ => h8) h8 a' (fun _ _ => rfl), hd]
  · intro a' ha' v fn94
    obtain ⟨hs, _⟩ := hL p (ModP.Fbar p) _ (mulAddPowMul N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : FinSubOne N q d), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v fn94
    exact ⟨b, hb.symm⟩

theorem fbar_fin_eq_gt_add_one_sumMap (hL : FactPrimeFieldFintypeImp) {m N : ℕ}
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p (ModP.Fbar p)))
    {P : Alg (ModP.Fbar p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P ∈ wtEq p _ (ModP.Fbar p) 1 D) :
    ev (ModP.Fbar p) (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p (ModP.Fbar p) m N fn221) P ∈
      wtEq p _ (ModP.Fbar p) 1 D := by
  have h := dep_mem_wtEq_one (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (sumMapRingHomAlgFin p (ModP.Fbar p) m N fn221) (c := 1) (fun l j hj => mem_wtEq_dep_iff.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (ModP.Fbar p) (Fin N) (m + 1) (Fin N) (fun j => fn221 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem fbar_fin_eq_gt_add_one_sumMem (hS : FactPrimeField19) {m N : ℕ}
    {P' : Alg (ModP.Fbar p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ wtEq p _ (ModP.Fbar p) 1 D) :
    ev (ModP.Fbar p) (fun _ : Fin N => m + 1) (sumMemAddOne p (ModP.Fbar p) m N) P' ∈
      wtEq p _ (ModP.Fbar p) 1 ((m + 1) * D) :=
  dep_mem_wtEq_one (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1)
      (sumMemAddOne p (ModP.Fbar p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => mem_wtEq_dep_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (ModP.Fbar p) m N k j hj a ha
      rw [wdeg_eq_mul_zero_add_succ_mul 1 k h0 hk ho]
      simp) hP

theorem fbar_fin_eq_gt_add_one_sumMem2 (hS : FactPrimeField19) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : Alg (ModP.Fbar p) fun _ : Fin N => m + 1} {r3 : ℝ}
    (hP : P' ∈ wtLE p _ (ModP.Fbar p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) r3) :
    ev (ModP.Fbar p) (fun _ : Fin N => m + 1) (sumMemAddOne p (ModP.Fbar p) m N) P' ∈
      wtLE p _ (ModP.Fbar p) ω' r3 :=
  dep_mem_wtLE ω' _ (sumMemAddOne p (ModP.Fbar p) m N) (fun k j hj => mem_wtLE_dep_iff.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (ModP.Fbar p) m N k j hj a ha
    exact le_of_eq (wdeg_eq_mul_zero_add_succ_mul ω' k h0 hk ho)) hP
end le_le

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem sumMem_mem_wtLE_fbar_add_sub (hL : FactPrimeFieldFintypeImp) (hR : FactPrimeFieldDecidableEqFin)
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1)
    (ω : FinSubOneFinSub N q d × Fin d → ℝ) (field7 : ℝ) (wn : Fin N → ℝ) (h8 h9 r4 r3 : ℝ)
    (h0 : ω (FinSubOneFinSub.f670928 ρ, i) = field7) (hn : ∀ k b, ω (FinSubOneFinSub.n ρ k b, i) = wn k)
    (hy : ∀ b j, ω (FinSubOneFinSub.y b j, i) = h9)
    (hu : ∀ k, wn k ≤ h8) (he : field7 + h9 ≤ h8) (hWr : 0 ≤ h8)
    (h10 : ∀ l, r4 ≤ (Fin.cases field7 wn : Fin (N + 1) → ℝ) l) (h11 : r4 ≤ h8)
    (hQ : fbarFinEqGt p N q d t σ B i (arg47 ρ) P ∈ wtLE p _ (ModP.Fbar p)
        (Fin.cases field7 wn : Fin (N + 1) → ℝ) r3) :
    sumMemFieldFbarSupport p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ a P ∈ wtLE p _ (ModP.Fbar p) ω
        (r3 + (h8 - r4)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := dep_mem_wtLE ω _ (casesMotiveEqGtWittVector2 p N q d t i ρ a)
    (casesMotive_coeff_mem_wtLE_fbar_cases_field N q d t hL i ρ a ω field7 wn h0 hn) (mem_wtLE_dep_sub I hQ)
  have hm : (monomial I 1 : Alg (ModP.Fbar p) fun _ : Fin (N + 1) => mulAddPowMul N q t + 1) ∈
      wtLE p _ (ModP.Fbar p) (Fin.cases 0 (fun _ => h8) : Fin (N + 1) → ℝ)
        (wdeg p (Fin.cases 0 (fun _ => h8) : Fin (N + 1) → ℝ) I) :=
    mem_wtLE_dep_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := dep_mem_wtLE ω _ (mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ a)
    (mapFbar_coeff_mem_wtLE_fbar_cases_zero N q d t hL hR σ B arg47 M M₀ n2 j₁ j₂ i ρ a ω h8 h9 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine mem_wtLE_dep2 ?_ (mul_mem_wtLE_dep_add h1 h2)
  have hI0 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
  have hlo : r4 * wdeg p 1 I ≤ wdeg p (Fin.cases field7 wn : Fin (N + 1) → ℝ) I := by
    rw [← wdeg_eq_mul_wdeg_one (fun _ => r4) r4 I (fun _ _ => rfl)]
    exact wdeg_le_wdeg2 h10 I
  have hhi : wdeg p (Fin.cases 0 (fun _ => h8) : Fin (N + 1) → ℝ) I ≤ h8 * wdeg p 1 I := by
    rw [← wdeg_eq_mul_wdeg_one (fun _ => h8) h8 I (fun _ _ => rfl)]
    refine wdeg_le_wdeg2 (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def prodMemEraseInclOf (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) :
    AlgFbarFinSubFinEq p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (X (FinSubOneFinSub.f670928 ρ, i)) ^ cn ρ) *
    X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ₀, i)) ^ (p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W) *
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.n' ρ₀, i)) ^ mulMulAddAdd N q d t *
    sumMemFieldFbarSupport p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a P

theorem pow_mul_sub_add_one_mul_div {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem prodMem_mem_wtLE_fbar_mul (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) (ω : FinSubOneFinSub N q d × Fin d → ℝ)
    (field7 wn h10 : ℝ) (h0 : ∀ ρ, ω (FinSubOneFinSub.f670928 ρ, i) = field7) (hn : ω (FinSubOneFinSub.n' ρ₀, i) = wn)
    (h11 : sumMemFieldFbarSupport p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ a P ∈ wtLE p _ (ModP.Fbar p) ω h10)
    (hsum : ∑ ρ, cn ρ = field25 N q d t * mulMulAddAdd N q d t) :
    prodMemEraseInclOf p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ₀ cn W a P ∈ wtLE p _ (ModP.Fbar p) ω
      (((field25 N q d t * mulMulAddAdd N q d t : ℕ) - cn ρ₀ : ℝ) * field7 +
        ((p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W : ℕ) :
            ℝ) * (field7 / (p : ℝ) ^ mulAddPowMul N q t) +
        mulMulAddAdd N q d t * wn + h10) := by
  have h1 := prod_mem_pow_mem_wtLE_dep_sum ω (Finset.univ.erase ρ₀)
    (fun ρ => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ, i)))
    cn (fun ρ => ω (FinSubOneFinSub.f670928 ρ, i)) (fun ρ _ => inclOf_eq_gt_add_one_mem_wtLE2 (mulAddPowMul N q t) ω _)
  have h2 := zero_succ_pos_varT_eq_gt_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) ω
      (FinSubOneFinSub.f670928 ρ₀, i)
    (p ^ mulAddPowMul N q t * (cn ρ₀ - mulMulAddAdd N q d t) - (mulAddPowMul N q t + 1) * W)
  have h3 := pow_mem_wtLE_dep (inclOf_eq_gt_add_one_mem_wtLE2 (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d)
      (mulAddPowMul N q t) ω (FinSubOneFinSub.n' ρ₀, i)) (mulMulAddAdd N q d t)
  refine mem_wtLE_dep2 (le_of_eq ?_) (mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add h1 h2) h3) h11)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
      ((field25 N q d t * mulMulAddAdd N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
        ((field25 N q d t * mulMulAddAdd N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section Sec35
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem inclOf_eq_gt_add_one_eq_zero2 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    inclOf p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : ι =>
            m + 1) ^ p ^ m := by
  rw [inclOf, aeval_X, genPt_eq_gt_add_one_coeff_zero, Nat.add_sub_cancel]
  try rfl

theorem inclOf_finSub_fin_eq_gt4 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn235, i)) -
            (∑ ρ, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.f670928 ρ, i))) ^
              field25 N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                  (X (FinSubOneFinSub.fn55, i)) ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
  have h := factPrime133 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inl 0))) i
      (one_le_addMul N q d t u)
  simpa [fieldKappaMulMulAdd, absInlEq29, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem inclOf_finSub_fin_eq_gt3 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.n' ρ, i)) -
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.f670928 ρ, i)) *
              inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn55, i)) ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
  have h := factPrime133 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inl ρ)) i
      (one_le_addMul N q d t u)
  simpa [fieldKappaMulMulAdd, absInlEq29, map_sub, map_mul, rename_X, map_X] using h
end Sec35

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
