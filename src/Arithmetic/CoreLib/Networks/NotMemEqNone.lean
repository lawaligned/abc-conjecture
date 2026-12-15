module

public import Arithmetic.CoreLib.Networks.PiProdEqSum

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS2
open Network

section impEqNoneSum
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem impEq_eq_eq {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (h : ∀ l, z ⟨i, l⟩ = some (x l)) :
    impEqNoneSum i T z = T x := by
  rw [impEqNoneSum, ite_eq_left h0, sum_eq_single x (fun x' _ hx' => ite_eq_right fun h' => hx' ?_) (by simp),
    ite_eq_left h]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (h l))

theorem ne_none_iff_eq (h : impEqNoneSum i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  obtain ⟨h0, h1⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => by_contra fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  rw [(ite_ne_right_iff.1 hx).1 l]
  exact Option.some_ne_none _
end impEqNoneSum

section compress
variable {A : Type} {n k : ℕ}

def Not_memEqNone (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ field47 : Fin k → A}

theorem orderEmbOfFin_eq (h : #P = k) {i : Fin n} (hi : i ∈ P) : ∃ j, P.orderEmbOfFin h j = i :=
  (P.range_orderEmbOfFin h).ge hi

theorem Not_memEqNone.ne_none_iff_mem (hc : Not_memEqNone P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => by_contra fun hP => hi (hc.1 i hP), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := orderEmbOfFin_eq h hi
  rw [hc.2]
  exact Option.some_ne_none _

theorem Not_memEqNone.eq257 (hc : Not_memEqNone P h η ξ) (hc' : Not_memEqNone P h η' ξ) : η = η' := by
  funext i
  by_cases hi : i ∈ P
  · obtain ⟨j, rfl⟩ := orderEmbOfFin_eq h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]

theorem Not_memEqNone.eq174 (hc : Not_memEqNone P h η ξ) (hc' : Not_memEqNone P h η field47) : ξ = field47 :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))

theorem notMem2 (h : #P = k) (ξ : Fin k → A) : ∃ η, Not_memEqNone P h η ξ :=
  ⟨Function.extend (P.orderEmbOfFin h) (fun j => some (ξ j)) fun _ => none,
    fun _ hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ P.orderEmbOfFin_mem h j),
    (P.orderEmbOfFin h).injective.extend_apply _ _⟩

theorem notMem (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, Not_memEqNone P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.1 ((hη _).2 (P.orderEmbOfFin_mem h j))
  exact ⟨ξ, fun i hi => not_not.1 fun h' => hi ((hη i).1 h'), hξ⟩

@[to_additive] theorem prod_orderEmb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← P.map_orderEmbOfFin_univ h]
  exact prod_map ..

theorem Not_memEqNone.sum_eq_sum4 (hc : Not_memEqNone P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P) fun i _ hi => by rw [hc.1 i hi, Option.elim_none], sum_orderEmb h]
  exact sum_congr rfl fun j _ => by rw [hc.2, Option.elim_some]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → Network)

open Classical in
def eq20 (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

omit [Fintype M] in
theorem mem28 {ω : Fin n → M} {m : M} {i : Fin n} : i ∈ eq20 ω m ↔ ω i = m := by simp [eq20]

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(eq20 ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)} {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, Not_memEqNone (eq20 ω p.1) (h p.1) (η p) (ξ p))
include hc

theorem prod_impEq_eq_gt : ∏ i, impEqNoneSum (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (piProd fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  refine (prod_orderEmb (h m) _).trans (prod_congr rfl fun j _ => ?_)
  have hj : ω ((eq20 ω m).orderEmbOfFin (h m) j) = m := mem28.1 (orderEmbOfFin_mem ..)
  rw [hj]
  exact impEq_eq_eq (fun m' l hm' => (hc ⟨m', l⟩).1 _ fun hi => hm' ((mem28.1 hi).symm.trans hj))
    fun l => (hc ⟨m, l⟩).2 j

theorem sum_field_add_sum : ∑ i, ((Y (ω i)).field7 + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (piProd fun m => pow (Y m) (k m)).fn149 ξ := by
  rw [sum_add_distrib, sum_comm, sum_eq_sum_mul_abs (fun m => m) ω fun m => (Y m).field7, add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun p _ => (hc p).sum_eq_sum4 _)
    (sum_congr rfl fun m _ => (mul_comm ..).trans (congrArg (fun r : ℕ => r * (Y m).field7) (h m)))

end CoreLib.Networks.NS2
