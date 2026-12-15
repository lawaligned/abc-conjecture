module
public import Arithmetic.CoreLib.JetTheory.PowEqExpandAdd

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSPowDvdMul
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def prodMemRange {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem prodMem_eq_prodMem_eq {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (prodMemRange b n ξ ν) = prodMemRange (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [prodMemRange, WittVector.map_coeff]

variable {T : Type*} [CommRing T]

theorem prodMem_eq_gt_map_eq_prod_mem (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    prodMemRange (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (zero3 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [prodMemRange, zero3, WittVector.map_coeff, sum_comp]

theorem pow_dvd_pow_mul (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (sumMemRangeMulPow p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (sumMemRangeMulPow p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [sumMemRangeMulPow, sum_comp, map_one, one_mul, pow_comp, X_comp, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add,
      map_mul, map_pow, map_natCast, Nat.cast_pow, mul_assoc]
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X ?_) _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)

theorem sumMem_eq_gt_ghostComponent (n : ℕ) (ξ : WittVector p T) :
    sumMemRangeMulPow p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  rw [← Finset.sum_range_diag_flip n (fun k j => C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem powDvd_pow_prodMem_eq {b : ℕ → T} {n : ℕ} (hb : PowDvdMul (p ^ n) (zero3 b (p ^ n)) (sumMemRangeMulPow p (fun _ => 1) n))
    (ξ : WittVector p T) : PowDvdMul (p ^ n) (prodMemRange (fun i => C (b i)) n (WittVector.map C ξ) X)
      (sumMemRangeMulPow p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [prodMem_eq_gt_map_eq_prod_mem, sumMem_eq_gt_ghostComponent]
  exact PowDvdMul.aux5 _ fun k _ =>
    (hb.comp (ξ.coeff k) (pow_ne_zero k hp.out.ne_zero)).congr (pow_dvd_pow_mul n k _)

theorem prodMem_eq_gt_map {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (prodMemRange (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [prodMem_eq_gt_map_eq_prod_mem, coeff_zero_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_pow, eval_X, zero_pow (pow_ne_zero k hp.out.ne_zero),
    mul_zero, ← coeff_zero_eq_eval_zero, zero_coeff_eq b (pow_pos hp.out.pos n), hb]

theorem pow_dvd_prodMem_eq [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (h6 : b 0 = 1)
    (hb : PowDvdMul (p ^ n) (zero3 b (p ^ n)) (sumMemRangeMulPow p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ prodMemRange (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      prodMemRange (fun i => C (b i)) n (WittVector.map C ξ) X * prodMemRange (fun i => C (b i)) n (WittVector.map C η) X := by
  have h := (powDvd_pow_prodMem_eq hb ξ).mul (powDvd_pow_prodMem_eq hb η)
  have e : sumMemRangeMulPow p (fun j => WittVector.ghostComponent j ξ) n + sumMemRangeMulPow p (fun j => WittVector.ghostComponent j η) n =
      sumMemRangeMulPow p (fun j => WittVector.ghostComponent j (ξ + η)) n := by
    simp only [sumMemRangeMulPow, map_add, add_mul, Finset.sum_add_distrib]
  rw [e] at h
  refine (powDvd_pow_prodMem_eq hb (ξ + η)).eq301 h ?_ (sumMem_coeff_zero_eq_zero hp.out.ne_zero _ _)
  simp only [mul_coeff_zero, prodMem_eq_gt_map h6, mul_one]

theorem prodMem_eq_gt_add {b : ℕ → ℤ_[p]} {n : ℕ} (h6 : b 0 = 1)
    (hb : PowDvdMul (p ^ n) (zero3 b (p ^ n)) (sumMemRangeMulPow p (fun _ => 1) n)) {S : Type*} [CommRing S] (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    prodMemRange (fun i => f (b i)) n (ξ + η) ν = prodMemRange (fun i => f (b i)) n ξ ν * prodMemRange (fun i => f (b i)) n η ν := by
  let x : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inl k)
  let y : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inr k)
  let g : MvPolynomial (ℕ ⊕ ℕ) ℤ_[p] →+* S := MvPolynomial.eval₂Hom f (Sum.elim ξ.coeff η.coeff)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])[X] →+* S := eval₂RingHom g ν
  have hC (z : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])) :
      WittVector.map G (WittVector.map C z) = WittVector.map g z := by
    ext k
    simp [G, WittVector.map_coeff]
  have hx : WittVector.map g x = ξ := by
    ext k
    simp [g, x, WittVector.map_coeff]
  have hy : WittVector.map g y = η := by
    ext k
    simp [g, y, WittVector.map_coeff]
  have hb' := hb.map (MvPolynomial.C (σ := ℕ ⊕ ℕ))
  simp only [zero_map_eq_zero, sumMem_map_eq_sumMem, map_one] at hb'
  have h := map_dvd G (pow_dvd_prodMem_eq (by simp [h6]) hb' x y)
  have hX : G X = ν := by simp [G]
  have hf (i : ℕ) : G (C (MvPolynomial.C (b i))) = f (b i) := by simp [G, g]
  simpa only [map_pow, map_sub, map_mul, prodMem_eq_prodMem_eq, hC, map_add, hx, hy, hX, hf, hν, zero_dvd_iff,
    sub_eq_zero] using h

end CoreLib.JetTheory.Jet.NSPowDvdMul
