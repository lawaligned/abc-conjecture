import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeFieldFintypeImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval
import Arithmetic.ExplicitBounds.SubspaceTheorem.DepMemWtLEOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime14
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

variable {p : ℕ} [Fact p.Prime]
section Sec53
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem wdeg_eq_sum_mem_support_mul_one (ω : ι → ℝ) (a : Mon dep) :
    wdeg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * varWt p v) := by
  rw [wdeg, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem one_alg_dep_mem_wtLE_dep_zero (ω : ι → ℝ) : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K ω 0)) 0

theorem mem_wtLE_dep2 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Alg K dep}
    (hQ : Q ∈ wtLE p dep K ω γ) :
    Q ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans hγ

theorem prod_mem_pow_mem_wtLE_dep_sum (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → Alg K dep) (e : σ → ℕ)
    (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ wtLE p dep K ω (β v)) : ∏ v ∈ s,
        f v ^ e v ∈ wtLE p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_alg_dep_mem_wtLE_dep_zero (p := p) (K := K) (dep := dep) ω
  | insert v s fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem dep_mem_wtLE {ι' : Type} {arg9 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (z : WittPt p ι (Alg K arg9))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ wtLE p arg9 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Alg K dep} {γ : ℝ} (hQ : Q ∈ wtLE p dep K W γ) : ev K dep z Q ∈ wtLE p arg9 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_wtLE_dep2 ?_ (prod_mem_pow_mem_wtLE_dep_sum ω a.support _ a
    (fun v => W v.1.1 * varWt p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← wdeg_eq_sum_mem_support_mul_one]
  exact mem_wtLE_dep_iff.1 hQ a ha

theorem dep_mem_wtLE2 {ι' : Type} {arg9 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : WittPt p ι (Alg K arg9))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ wtLE p arg9 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Alg K dep} {γ : ℝ} (hQ : Q ∈ wtLE p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ wtLE p arg9 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_wtLE_dep2 ?_ (prod_mem_pow_mem_wtLE_dep_sum ω a.support _ a
    (fun v => W v.1.1 * varWt p v) fun v fn94 => hz v.1.1 (hS a ha v fn94) v.1.2 v.2))
  rw [← wdeg_eq_sum_mem_support_mul_one]
  exact mem_wtLE_dep_iff.1 hQ a ha

theorem wdeg_eq_mul_wdeg_one (ω : ι → ℝ) (W : ℝ) (a : Mon dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    wdeg p ω a = W * wdeg p 1 a := by
  rw [wdeg_eq_sum_mem_support_mul_one, wdeg_eq_sum_mem_support_mul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v fn94 => by rw [h v fn94, Pi.one_apply]; ring

theorem mem_wtLE {ω : ι → ℝ} {γ : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtEq p dep K ω γ) :
    Q ∈ wtLE p dep K ω γ :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hQ a ha).le

end Sec53

section Sec147
variable (N q d t u : ℕ)

theorem field_mul_mulMul_eq : field25 N q d t * mulMulAddAdd N q d t = d * ((mulAddPowMul N q t + 1) * mulKappa9Add N q d t + mulMulAddAdd N q d t) := by
  unfold field25 mulKappa9Add; ring

theorem one_le_field {d : ℕ} (hd : 1 ≤ d) : 1 ≤ field25 N q d t := by
  unfold field25
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((mulAddPowMul N q t + 1) * N * (kappa9 N q t + kappa8 N q)))

theorem add_mul_le_mulMul : 4 + 4 * d * N ≤ mulMulAddAdd N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have hN : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold mulMulAddAdd kappa11
  nlinarith [Nat.zero_le ((4 * mulAddPowMul N q t + 4) * (mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1))]

theorem mulMul_mul_field_add : mulMulAddAdd N q d t * (field25 N q d t + 1) + mulKappa9Add N q d t + 1 ≤ mulMulMulAdd N q d t := by
  unfold mulMulMulAdd
  set S := mulMulAddAdd N q d t * (field25 N q d t + 1) + mulKappa9Add N q d t + kappa9MulMulAdd N q t + mulDefMulMul N q t + 4
  calc mulMulAddAdd N q d t * (field25 N q d t + 1) + mulKappa9Add N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem mulAdd_add_one_mul_mulKappa_le_addMul : (mulAddPowMul N q t + 1) * mulKappa9Add N q d t ≤ addMulAddAddMulAddAdd N q d t u := by
  have key : ∀ S : ℕ, mulAddPowMul N q t + 1 ≤ S → mulKappa9Add N q d t ≤ S → (mulAddPowMul N q t + 1) * mulKappa9Add N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (mulAddPowMul N q t + 1) * mulKappa9Add N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold addMulAddAddMulAddAdd
  exact key _ (by omega) (by omega)

theorem one_le_addMul : 1 ≤ addMulAddAddMulAddAdd N q d t u := by
  unfold addMulAddAddMulAddAdd
  exact Nat.one_le_pow _ _ (by omega)

theorem absZero_zero_div_eq_mul_kappa11_mul {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    absZeroEq24 N q d t u h' 0 / d = (2 * kappa11 N q d t * field25 N q d t + kappa11 N q d t + 1) * mulMulAddAdd N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [absZeroEq24]
  field_simp
end Sec147

section Sec108
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mul_le_mul7 {M M' M'' : Submodule K (Alg K dep)} (h : M' ≤ M'') : M * M' ≤
    M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem mul_mem_mul_wtLE_dep_one_add {M : Submodule K (Alg K dep)} {x y : ℝ} {F G : Alg K dep}
    (hF : F ∈ M * wtLE p dep K 1 x)
    (hG : G ∈ wtLE p dep K 1 y) : G * F ∈ M * wtLE p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mul_mem_wtLE_dep_add hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem mem_mul_wtLE_dep5 {M : Submodule K (Alg K dep)} {x y : ℝ} (hxy : x ≤ y) {F : Alg K dep}
    (hF : F ∈ M * wtLE p dep K 1 x) : F ∈ M * wtLE p dep K 1 y :=
  mul_le_mul7 (fun _ h => mem_wtLE_dep2 hxy h) hF

theorem pow_sub_pow_mul_mem_mul_wtLE {M : Submodule K (Alg K dep)} {x y F : Alg K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ wtLE p dep K 1 c) (hy : y ∈ wtLE p dep K 1 c) (hF : F ∈ wtLE p dep K 1 c')
    (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * wtLE p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mul_mem_wtLE_dep_add (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine mem_wtLE_dep2 ?_ (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hx a) (pow_mem_wtLE_dep hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) =
        T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end Sec108

section objects
variable (p) (N q d t : ℕ)

abbrev AlgFbarFinSubFinEq : Type := Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1

abbrev AlgFbarFinSub : Type := Alg (ModP.Fbar p) fun _ : FinSubOne N q d × Fin d => mulAddPowMul N q t + 1

def zeroSucc_posDefFinSub (l : FinSubOneFinSub N q d × Fin d) : VarT fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def casesMotiveEqGtWittVector2 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin (N + 1)) (AlgFbarFinSubFinEq p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (AlgFbarFinSubFinEq p N q d t))
    (genPt p _ (ModP.Fbar p) (FinSubOneFinSub.f670928 ρ, i)) fun k =>
      ∑ b, WittVector.map (C : ModP.Fbar p →+* AlgFbarFinSubFinEq p N q d t) (a b) *
        genPt p _ (ModP.Fbar p) (FinSubOneFinSub.n ρ k b, i)

def casesMotiveEqGtWittVector (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin (N + 1)) (AlgFbarFinSub p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (AlgFbarFinSub p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : ModP.Fbar p →+* AlgFbarFinSub p N q d t) (-a b) *
      genPt p _ (ModP.Fbar p) ((.inl (ρ, k, b) : FinSubOne N q d), i)

variable {R : Type} [CommRing R]

def fbarFinEqGt (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) :
    Alg (ModP.Fbar p) fun _ : Fin (N + 1) => mulAddPowMul N q t + 1 :=
  ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMemAddOne p (ModP.Fbar p) (mulAddPowMul N q t) N)
    (ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
      (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N (mapInvDefFactPrime p N q d σ B i f)) P)

def mapFbarFinEq (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) : WittPt p (Fin (N + 1)) (AlgFbarFinSubFinEq p N q d t) :=
  WittPt.map (ev (ModP.Fbar p) (fun _ : FinSubOne N q d × Fin d => mulAddPowMul N q t + 1)
    (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))).toRingHom (casesMotiveEqGtWittVector p N q d t i ρ a)

def sumMemFieldFbarSupport (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) :
    AlgFbarFinSubFinEq p N q d t :=
  ∑ I ∈ (field42 p _ (ModP.Fbar p) (fbarFinEqGt p N q d t σ B i (arg47 ρ) P)).support with wdeg p 1 I < 1,
    ev (ModP.Fbar p) _ (casesMotiveEqGtWittVector2 p N q d t i ρ a)
        (D p (ModP.Fbar p) I (fbarFinEqGt p N q d t σ B i (arg47 ρ) P)) *
      ev (ModP.Fbar p) _ (mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem map_sumMem_eq_sumMem_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (sumMemRangeTeichmullerCoeff p n y) = sumMemRangeTeichmullerCoeff p n (WittVector.map f y) := by
  simp only [sumMemRangeTeichmullerCoeff, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_sumMem_eq_truncate_sumMem {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n)
    {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (sumMemRangeTeichmullerCoeff p k y) = WittVector.truncate n (sumMemRangeTeichmullerCoeff p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 h) 0 hn
  simp only [sumMemRangeTeichmullerCoeff, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem truncate_sumMem_mul_eq_truncate_teichmuller {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (sumMemRangeTeichmullerCoeff p n y * y) =
        WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [mul_comm (sumMemRangeTeichmullerCoeff p n y) y, map_pow]
  exact factPrime122 p S n y j hj

theorem truncate_map_eq_gt_alg_eq_gt {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittPt p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map
        (ev K (fun _ : ι => n) z : Alg K (fun _ : ι => n) →+* S)
      (genPt p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  truncate_dep_map_dep (dep := fun _ : ι => n) (K := K) z l

theorem map_alg_ringHom_map_ringHom_alg_eq {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittPt p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : Alg K dep →+* S)
        (WittVector.map (C : K →+* Alg K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

theorem genPt_eq_gt_add_one_coeff_zero {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (genPt p (fun _ : ι => m + 1) K l).coeff 0 =
        X (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : ι => m + 1) := by
  simp only [genPt, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem eval₂MapCompEqGt_mulAdd_add_one {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1) ((.inl (ρ, k, b) : FinSubOne N q d), i) =
      genPt p _ (ModP.Fbar p) (FinSubOneFinSub.n ρ k b, i) - genPt p _ (ModP.Fbar p) (FinSubOneFinSub.f670928 ρ, i) *
        ∑ j, WittVector.map (C : ModP.Fbar p →+* AlgFbarFinSubFinEq p N q d t) (σ i (B (arg47 ρ) k j)) *
          genPt p _ (ModP.Fbar p) (FinSubOneFinSub.y b j, i) := by
  simp only [eval₂MapCompEqGt, fieldKappaMulMulAdd, absInlEq29, fn89, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section Sec138
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem zeroSucc_f670928_pow_add_one_mul (hF : FactPrimeFieldCharPMatrix) (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (h6 : (σ i (B (arg47 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (z : WittPt p (Fin N) S) (x : S),
      ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) z P) :
    X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ, i)) ^ ((mulAddPowMul N q t + 1) * W) *
        ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a) P =
      ev (ModP.Fbar p) (fun _ : Fin (N + 1) => mulAddPowMul N q t + 1)
        (casesMotiveEqGtWittVector2 p N q d t i ρ a + mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ a)
        (fbarFinEqGt p N q d t σ B i (arg47 ρ) P) := by
  classical
  set z := casesMotiveEqGtWittVector2 p N q d t i ρ a + mapFbarFinEq p N q d t σ B arg47 M M₀ n2 j₁ j₂ i ρ a with hz
  set ε : WittVector p (AlgFbarFinSubFinEq p N q d t) := genPt p _ (ModP.Fbar p) (FinSubOneFinSub.f670928 ρ, i) with hε
  set x := sumMapFbar p N q d (mulAddPowMul N q t + 1) i a with hx
  set x2 : Matrix (Fin N) (Fin N) (WittVector p (ModP.Fbar p)) := (B (arg47 ρ)).map (σ i) with h8
  have hdet' : x2.det.coeff 0 ≠ 0 := by
    rw [h8, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h6
  set w : WittPt p (Fin N) (AlgFbarFinSubFinEq p N q d t) := fun j => sumMemRangeTeichmullerCoeff p (mulAddPowMul N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ, i)) := genPt_eq_gt_add_one_coeff_zero (mulAddPowMul N q t) _
  have h1 : ev (ModP.Fbar p) (fun _ : Fin N => (mulAddPowMul N q t + 1)) w P =
      X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ, i)) ^ ((mulAddPowMul N q t + 1) * W) * ev (ModP.Fbar p) _ x P := by
    have e1 : ev (ModP.Fbar p) (fun _ : Fin N => (mulAddPowMul N q t + 1)) w =
        ev (ModP.Fbar p) _ (fun j => WittVector.teichmuller p
            (X (zeroSucc_posDefFinSub N q d t (FinSubOneFinSub.f670928 ρ, i)) ^ (mulAddPowMul N q t + 1)) * x j) := by
      refine eq152 fun j => ?_
      show WittVector.truncate (mulAddPowMul N q t + 1) (sumMemRangeTeichmullerCoeff p (mulAddPowMul N q t + 1) ε * ε * x j) =
          WittVector.truncate (mulAddPowMul N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, truncate_sumMem_mul_eq_truncate_teichmuller, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (ModP.Fbar p) (mulAddPowMul N q t) N x2 hdet' (AlgFbarFinSubFinEq p N q d t) w P
  have h9 : z 0 = ε := by
    simp [hz, casesMotiveEqGtWittVector2, mapFbarFinEq, casesMotiveEqGtWittVector, WittPt.map, hε]
  have h10 : ∀ k : Fin N, WittVector.truncate (mulAddPowMul N q t + 1) (z k.succ) =
      WittVector.truncate (mulAddPowMul N q t + 1)
      (∑ b, WittVector.map (C : (ModP.Fbar p) →+* AlgFbarFinSubFinEq p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (ModP.Fbar p) →+* AlgFbarFinSubFinEq p N q d t) (σ i (B (arg47 ρ) k j)) *
          genPt p _ (ModP.Fbar p) (FinSubOneFinSub.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (ModP.Fbar p) →+* AlgFbarFinSubFinEq p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (ModP.Fbar p) →+* AlgFbarFinSubFinEq p N q d t)
            (σ i (B (arg47 ρ) k j)) * genPt p _ (ModP.Fbar p) (FinSubOneFinSub.y b j, i)) =
        ∑ b, WittVector.map (C : (ModP.Fbar p) →+* AlgFbarFinSubFinEq p N q d t) (a b) * genPt p _
            (ModP.Fbar p) (FinSubOneFinSub.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (ModP.Fbar p) (AlgFbarFinSubFinEq p N q d t)) (-a b) *
          eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)
              ((.inl (ρ, k, b) : FinSubOne N q d), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [eval₂MapCompEqGt_mulAdd_add_one, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, casesMotiveEqGtWittVector2, mapFbarFinEq, casesMotiveEqGtWittVector, WittPt.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, map_alg_ringHom_map_ringHom_alg_eq, truncate_map_eq_gt_alg_eq_gt]
  have h3 : ev (ModP.Fbar p) (fun _ : Fin N => (mulAddPowMul N q t + 1))
      (WittPt.map (ev (ModP.Fbar p) (fun _ : Fin (N + 1) => (mulAddPowMul N q t + 1)) z :
          (Alg (ModP.Fbar p) fun _ : Fin (N + 1) => mulAddPowMul N q t + 1) →+* AlgFbarFinSubFinEq p N q d t)
      (sumMemAddOne p (ModP.Fbar p) (mulAddPowMul N q t) N)) =
      ev (ModP.Fbar p) _ (fun k => ∑ j, WittVector.map
          (algebraMap (ModP.Fbar p) (AlgFbarFinSubFinEq p N q d t)) (x2 k j) * w j) := by
    refine eq152 fun k => ?_
    show WittVector.truncate (mulAddPowMul N q t + 1) (WittVector.map
        (ev (ModP.Fbar p) (fun _ : Fin (N + 1) => (mulAddPowMul N q t + 1)) z :
            (Alg (ModP.Fbar p) fun _ : Fin (N + 1) => mulAddPowMul N q t + 1) →+* AlgFbarFinSubFinEq p N q d t)
      (sumMemRangeTeichmullerCoeff p (mulAddPowMul N q t + 1) (genPt p _ (ModP.Fbar p) 0) * genPt p _
          (ModP.Fbar p) k.succ)) = _
    rw [map_mul, map_sumMem_eq_sumMem_map, map_mul, truncate_sumMem_eq_truncate_sumMem (Nat.succ_pos _)
        (truncate_map_eq_gt_alg_eq_gt (mulAddPowMul N q t + 1) z 0),
      truncate_map_eq_gt_alg_eq_gt (mulAddPowMul N q t + 1) z k.succ, h9, h10 k, ← map_mul]
    refine congrArg (WittVector.truncate (mulAddPowMul N q t + 1)) ?_
    simp only [hw, hx, sumMapFbar, h8, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [fbarFinEqGt, eq_map_ringHom, h3, show mapInvDefFactPrime p N q d σ B i (arg47 ρ) = x2⁻¹ from rfl, h2, h1]
end Sec138

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
