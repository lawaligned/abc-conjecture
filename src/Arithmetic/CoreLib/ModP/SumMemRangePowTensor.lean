module

public import Arithmetic.CoreLib.ModP.OneZeroOneDetFinTwoDef
public import Arithmetic.CoreLib.ModP.AlgHomGeneralPosition

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace CoreLib.ModP.NSAlgHomEq
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def mapPushTensor (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem mapPush_one_eq_push (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (mapPushTensor A φ z).1 = push A φ z.1 := rfl
@[simp] theorem const_eq_one_eq (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem AlgHomEqZero.eq144 (hP : AlgHomEqZero K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, mapPushTensor A φ z = mapPushTensor A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure ImpAddEq (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  addEqMul : ∀ a b, e (a + b) = e a * e b
  oneEqSum : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace ImpAddEq
variable (p : ImpAddEq K A)

def sumMemRangePowTensor (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_sumMem_eq_sumMem (φ : P →ₐ[K] R) (α : P) : push A φ (p.sumMemRangePowTensor α) = p.sumMemRangePowTensor (φ α) := by
  simp [sumMemRangePowTensor, map_sum]

theorem sumMem_algebraMap_tensor_eq (a : K) : (p.sumMemRangePowTensor (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.oneEqSum, TensorProduct.tmul_sum, sumMemRangePowTensor]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem sumMem_tensor_eq_one (a : K) : (p.sumMemRangePowTensor a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.sumMem_algebraMap_tensor_eq a

theorem sumMem_zero_tensor_eq : (p.sumMemRangePowTensor (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.addEqMul 0 0
  have := p.sumMem_algebraMap_tensor_eq (R := R) 0
  rwa [map_zero, h] at this

theorem sumMem_add_tensor_eq [Infinite K] (a b : R) : (p.sumMemRangePowTensor (a + b) : R ⊗[K] A) = p.sumMemRangePowTensor a * p.sumMemRangePowTensor b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := eq146 (K := K) 1 1 a b
  have : (p.sumMemRangePowTensor (a' + b') : GeneralPosition K ⊗[K] A) = p.sumMemRangePowTensor a' * p.sumMemRangePowTensor b' := algHom_generalPosition.ext fun ψ => by
    simp [push_sumMem_eq_sumMem, sumMem_tensor_eq_one, p.addEqMul]
  simpa [push_sumMem_eq_sumMem] using congrArg (push A φ) this

def twistBy [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.sumMemRangePowTensor α, p.sumMemRangePowTensor (-α), by rw [← sumMem_add_tensor_eq, add_neg_cancel, sumMem_zero_tensor_eq], by rw [← sumMem_add_tensor_eq, neg_add_cancel, sumMem_zero_tensor_eq]⟩

variable [Infinite K]
@[simp] theorem twistBy_one_eq_sumMem (α : R) : (p.twistBy α).1 = p.sumMemRangePowTensor α := rfl
theorem twistBy_add_eq_twistBy_mul_twistBy (a b : R) : p.twistBy (a + b) = p.twistBy a * p.twistBy b := Units.ext (p.sumMem_add_tensor_eq a b)
theorem mapPush_twistBy_eq_twistBy (φ : P →ₐ[K] R) (α : P) : mapPushTensor A φ (p.twistBy α) = p.twistBy (φ α) := Units.ext (p.push_sumMem_eq_sumMem φ α)
theorem twistBy_algebraMap_eq_const (a : K) : p.twistBy (algebraMap K R a) = const R (p.e a) := Units.ext (p.sumMem_algebraMap_tensor_eq a)
theorem twistBy_eq_const (a : K) : p.twistBy a = const K (p.e a) := p.twistBy_algebraMap_eq_const a
end ImpAddEq

def mulSubInv {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem mul_eq_mulSub {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : mul7 u v t = mulSubInv u v t := by
  simp [mul7, mulSubInv]

theorem eq231 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem oneZero_matrix_fin_eq (a : R) : (oneZeroOne a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem oneZero_matrix_fin_eq_one_zero_one (a : R) : (oneZeroOneDet_fin_twoDef a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem invZero_matrix_fin_eq (t : Rˣ) : (invZeroDet_fin_two t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem oneZero_add_eq_oneZero_mul_oneZero (a b : R) : oneZeroOne (a + b) = oneZeroOne a * oneZeroOne b := by
  apply eq231
  simp [oneZero_matrix_fin_eq]

theorem oneZero_add_eq_oneZero (a b : R) : oneZeroOneDet_fin_twoDef (a + b) = oneZeroOneDet_fin_twoDef a * oneZeroOneDet_fin_twoDef b := by
  apply eq231
  simp [oneZero_matrix_fin_eq_one_zero_one, add_comm]

theorem map_oneZero_eq_oneZero (f : P →+* R) (a : P) : SpecialLinearGroup.map f (oneZeroOne a) = oneZeroOne (f a) := by
  apply eq231
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem map_oneZero_eq_oneZero2 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (oneZeroOneDet_fin_twoDef a) = oneZeroOneDet_fin_twoDef (f a) := by
  apply eq231
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem mulSub_oneZero_specialLinearGroup_fin (t : Rˣ) : ((mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [mulSubInv, oneZero_matrix_fin_eq, oneZero_matrix_fin_eq_one_zero_one]

theorem mulSub_oneZero_mul_oneZero_eq_oneZero_sub (t : Rˣ) (a : R) :
    mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t * oneZeroOne a = oneZeroOneDet_fin_twoDef (-a * (t⁻¹ : Rˣ) ^ 2) * mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t := by
  apply eq231
  simp [mulSub_oneZero_specialLinearGroup_fin, oneZero_matrix_fin_eq, oneZero_matrix_fin_eq_one_zero_one, pow_two, mul_assoc, mul_comm a]

theorem mulSub_oneZero_mul_oneZero (t : Rˣ) (b : R) :
    mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t * oneZeroOneDet_fin_twoDef b = oneZeroOne (-(t ^ 2 * b)) * mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t := by
  apply eq231
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [mulSub_oneZero_specialLinearGroup_fin, oneZero_matrix_fin_eq, oneZero_matrix_fin_eq_one_zero_one, this]

theorem mulSub_oneZero_mul_mulSub (t : Rˣ) : mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t * (mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef 1)⁻¹ = invZeroDet_fin_two t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply eq231
  simp [mulSub_oneZero_specialLinearGroup_fin, invZero_matrix_fin_eq]

theorem invZero_mul_eq_invZero (s t : Rˣ) : invZeroDet_fin_two (s * t) = invZeroDet_fin_two s * invZeroDet_fin_two t := by
  apply eq231
  simp [invZero_matrix_fin_eq, mul_comm]

structure Struct41 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : ImpAddEq K A
  v : ImpAddEq K A
  eqOneZero2 : ∀ a, u.e a = ρ (oneZeroOne a)
  eqOneZero3 : ∀ a, v.e a = ρ (oneZeroOneDet_fin_twoDef a)

namespace Struct41
variable [Infinite K] (r : Struct41 K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := mulSubInv r.u.twistBy r.v.twistBy t

theorem mapPush_eq_map_imp_mul (φ : P →ₐ[K] R) (t : Pˣ) : mapPushTensor A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, mulSubInv, ImpAddEq.mapPush_twistBy_eq_twistBy]

theorem eq_const_mulSub_oneZero (t : Kˣ) : r.n₀ t = const K (r.ρ (mulSubInv oneZeroOne oneZeroOneDet_fin_twoDef t)) := by
  simp only [n₀, mulSubInv, ImpAddEq.twistBy_eq_const, r.eqOneZero2, r.eqOneZero3, map_mul]

theorem mul_twistBy_eq_twistBy_sub_mul_inv (t : Rˣ) (a : R) : r.n₀ t * r.u.twistBy a = r.v.twistBy (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := eq146 (K := K) 1 t a 0
  have : r.n₀ t' * r.u.twistBy a' = r.v.twistBy (-a' * (t'⁻¹ : (GeneralPosition K)ˣ) ^ 2) * r.n₀ t' := algHom_generalPosition.eq144 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (mulSub_oneZero_mul_oneZero_eq_oneZero_sub (Units.map (ψ : GeneralPosition K →* K) t') (ψ a'))
    simpa [mapPush_eq_map_imp_mul, ImpAddEq.mapPush_twistBy_eq_twistBy, eq_const_mulSub_oneZero, ImpAddEq.twistBy_eq_const, r.eqOneZero2, r.eqOneZero3] using this
  simpa [mapPush_eq_map_imp_mul, ImpAddEq.mapPush_twistBy_eq_twistBy] using congrArg (mapPushTensor A φ) this

theorem mul_twistBy_eq_twistBy (t : Rˣ) (b : R) : r.n₀ t * r.v.twistBy b = r.u.twistBy (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := eq146 (K := K) 1 t b 0
  have : r.n₀ t' * r.v.twistBy b' = r.u.twistBy (-(t' ^ 2 * b')) * r.n₀ t' := algHom_generalPosition.eq144 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (mulSub_oneZero_mul_oneZero (Units.map (ψ : GeneralPosition K →* K) t') (ψ b'))
    simpa [mapPush_eq_map_imp_mul, ImpAddEq.mapPush_twistBy_eq_twistBy, eq_const_mulSub_oneZero, ImpAddEq.twistBy_eq_const, r.eqOneZero2, r.eqOneZero3] using this
  simpa [mapPush_eq_map_imp_mul, ImpAddEq.mapPush_twistBy_eq_twistBy] using congrArg (mapPushTensor A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem mapPush_eq_map_imp (φ : P →ₐ[K] R) (t : Pˣ) : mapPushTensor A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, mapPush_eq_map_imp_mul]

theorem eq_const_invZero (t : Kˣ) : r.h₀ t = const K (r.ρ (invZeroDet_fin_two t)) := by
  simp only [h₀, eq_const_mulSub_oneZero, ← mulSub_oneZero_mul_mulSub, map_mul, map_inv]

theorem mul_eq_mul13 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := eq146 (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := algHom_generalPosition.eq144 fun ψ => by
    simp [mapPush_eq_map_imp, eq_const_invZero, invZero_mul_eq_invZero]
  simpa [mapPush_eq_map_imp] using congrArg (mapPushTensor A φ) this

theorem one_eq_sum_mem (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (invZeroDet_fin_two t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := eq146 (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : GeneralPosition K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (GeneralPosition K)ˣ) : GeneralPosition K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : GeneralPosition K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, push_tensor_eq_tensor, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (GeneralPosition K)ˣ) : GeneralPosition K) ⊗ₜ π i := algHom_generalPosition.ext fun ψ => by
    rw [hp, ← mapPush_one_eq_push, mapPush_eq_map_imp, eq_const_invZero, const_eq_one_eq, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← mapPush_one_eq_push, mapPush_eq_map_imp]

theorem of_exists7 (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (oneZeroOne a) = r.u.twistBy a) ∧
      (∀ b, ϱ (oneZeroOneDet_fin_twoDef b) = r.v.twistBy b) ∧ (∀ t, ϱ (invZeroDet_fin_two t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), mul7 r.u.twistBy r.v.twistBy t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    mul_eq_mulSub r.u.twistBy r.v.twistBy (Units.mk0 t ht)
  have hw₁ : mul7 r.u.twistBy r.v.twistBy (1 : F) = r.n₀ 1 := mul_eq_mulSub r.u.twistBy r.v.twistBy (1 : Fˣ)
  obtain ⟨ϱ, hu, fn94⟩ := mul_oneZero_eq_and (F := F) r.u.twistBy r.v.twistBy r.u.twistBy_add_eq_twistBy_mul_twistBy r.v.twistBy_add_eq_twistBy_mul_twistBy
    (fun t ht a => by rw [hw t ht, mul_twistBy_eq_twistBy_sub_mul_inv]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, mul_twistBy_eq_twistBy]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.mul_eq_mul13 _ _).symm)
  refine ⟨ϱ, hu, fn94, fun t => ?_, fun g => ?_⟩
  · simp only [← mulSub_oneZero_mul_mulSub, h₀, n₀, mulSubInv, map_mul, map_inv, hu, fn94]
  · have := MonoidHom.eq_of_eqOn_dense (closure_range_oneZero_eq (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, map_oneZero_eq_oneZero, hu, ImpAddEq.twistBy_algebraMap_eq_const, r.eqOneZero2]
        · simp only [MonoidHom.comp_apply, map_oneZero_eq_oneZero2, fn94, ImpAddEq.twistBy_algebraMap_eq_const, r.eqOneZero3])
    exact DFunLike.congr_fun this g
end Struct41
end CoreLib.ModP.NSAlgHomEq
