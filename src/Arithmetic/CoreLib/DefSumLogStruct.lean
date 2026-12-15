module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace CoreLib

variable {V V' : Type} {X Y : V → Type}

def fn15 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

def ExistsImpEq [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = fn15 A T x

def ExistsImpEqGtDef [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = fn15 (fun v a b => (A v a b : ℚ)) T x

def tensorProd (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

def aux3 {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ) (z : ∀ v, ∀ i, X i v) : ℚ :=
  ∏ i, T i fun v => z v i

def powerOf (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ := ∏ i, T fun v => z v i

def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ := T fun v => z (h v) v

def allEq {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

def eqGt18 {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ := G (z u).2 fun v => (z v).1

def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

def aux7 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → SignType)
    (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  fn15 (fun v a b => (A v a b : ℚ)) T

def ExistsFinImpSignTypeFin [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ), ∀ x,
    |θ * S x - ∑ j, (aux7 (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

structure MemSetImp where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1, K * f (K * C) + K * C ≤ h C

def MemSetImp.memEqUniv : MemSetImp where
  mem := Set.univ
  const _ := trivial
  max f _ g _ := ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

def MemSetImp.memEqAbs (A : ℕ) (hA : 1 ≤ A) : MemSetImp where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC => (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    linarith

def ZeroLtImpExistsMem (O : MemSetImp) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ ExistsFinImpSignTypeFin θ (Real.exp (-C * n)) J (powerOf n S) (powerOf n T)

def LeSumProd [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ x, ∀ i ≤ e, (∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * Polynomial.C (T z)).coeff i = if i = e then S x else 0

structure Struct33 (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [arg8 : Fintype V]
  [arg11 : DecidableEq V]
  [arg35 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] Struct33.arg8 Struct33.arg11 Struct33.arg35

abbrev defSumLogStruct {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (y : V → P) :
    Struct33 P :=
  ⟨V, X, T, y⟩

noncomputable def Struct33.sumLogCard {P : Type} (x : Struct33 P) : ℝ := ∑ v, Real.log (Fintype.card (x.X v))

def Struct33.ExistsFinsetNe {P : Type} (x : Struct33 P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧ ∑ v, Real.log (A v).card ≤ N

structure ImpZeroImp (P : Type) where
  val : Struct33 P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (y : V → P),
    val (defSumLogStruct (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), ExistsImpEq S T → S ≠ 0 → val (defSumLogStruct S y) ≤ val (defSumLogStruct T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
    val (defSumLogStruct (tensorProd S T) y) = val (defSumLogStruct S y) + val (defSumLogStruct T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P), T ≠ 0 →
    val (defSumLogStruct (push h T) y) = val (defSumLogStruct T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (S T : (∀ v, X v) → ℚ)
    (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 → val (defSumLogStruct (S + T) y) ≤ max (val (defSumLogStruct S y)) (val (defSumLogStruct T y)) +
      val (defSumLogStruct (allEq (A := Bool) (univ : Finset V)) y)
  impFintypeDecidableEqFintypeImp : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (defSumLogStruct T y) = 0

namespace ImpZeroImp
variable {P : Type} (F : ImpZeroImp P)

noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (defSumLogStruct (allEq (A := Bool) (univ : Finset V)) y) / Real.log 2

noncomputable def d (p q : P) : ℝ := F.g ![p, q]

def Struct19 (O : MemSetImp) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S → Integral T → S ≠ 0 → T ≠ 0 → ZeroLtImpExistsMem O S T →
    F.val (defSumLogStruct S y) ≤ F.val (defSumLogStruct T y)

abbrev StructMemEqDef : Prop := F.Struct19 MemSetImp.memEqUniv

def Pred2 (F G : ImpZeroImp P) : Prop := ∀ x, F.val x ≤ G.val x

end ImpZeroImp

structure ImpZero (P : Type) extends ImpZeroImp P where
  geodPt : P → P → ℝ → P
  memIccZero : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, toImpZeroImp.d p (geodPt p q r) = r * toImpZeroImp.d p q ∧
    toImpZeroImp.d (geodPt p q r) q = (1 - r) * toImpZeroImp.d p q

def ExistsImpZeroFin (O : MemSetImp) : Prop :=
  ∃ F : ImpZeroImp (Fin 4), F.Struct19 O ∧ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

end CoreLib
