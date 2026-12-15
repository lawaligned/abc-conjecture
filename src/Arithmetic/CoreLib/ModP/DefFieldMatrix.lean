module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
open ProjLine FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def oneComapEqGt (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem mem_one_iff_mem_oneComap {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ oneComapEqGt A := Iff.rfl
theorem oneComap_le_oneComap {A B : M.Sub Unit} (h : A ≤ B) : oneComapEqGt A ≤ oneComapEqGt B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def defFieldMatrix (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def varWt (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem eq_zero28 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem actOn_eq_sum {e : ℕ} (f : Fin e → M.W) : actOn M.W (ev K e) f () = ∑ i, f i := by simp [actOn_eq_sum_smul, ev]

theorem zero_eq_sum {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem actOn_varWt_eq_sum {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    actOn M.W (varWt K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [actOn_eq_sum_smul, varWt]

private theorem sum_fin_lt_zero {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem actOn_varWt_eq_add {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (actOn M.W (varWt K e) f) = co (j + 1) f := by
  simp only [co, actOn_varWt_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_fin_lt_zero (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem eq_zero4 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : actOn M.W (varWt K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (actOn_varWt_eq_sum f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def Struct38 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  boxProd (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (boxProd fun j : Fin e => P (l - j)).pullback (defFieldMatrix K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (Struct38 A A' P e l).map (ev K e)

variable {A A' P}
theorem mem_struct_one_iff {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (Struct38 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ oneComapEqGt (A i) ∧ f i ∈ oneComapEqGt (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ oneComapEqGt (P (l - j)) := by
  refine and_congr (mem_boxProd_one_iff_eq_gt_mem _ _) ((mem_boxProd_one_iff_eq_gt_mem _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [eq_zero28 hj]; exact zero_mem _

theorem mem_oneComap_val_iff {e : ℕ} {l : ℤ} {y : M.W} : y ∈ oneComapEqGt (Val A A' P e l) ↔ ∃ f ∈ (Struct38 A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (actOn_eq_sum f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (actOn_eq_sum f).trans h⟩⟩

theorem val_le (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := mem_oneComap_val_iff.1 (mem_one_iff_mem_oneComap.1 hy)
  have := (mem_struct_one_iff.1 hf).2 0
  rwa [zero_eq_sum, h, Nat.cast_zero, sub_zero] at this

theorem struct_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : Struct38 A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_struct_one_iff.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem actOn_varWt_mem_struct {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (Struct38 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    actOn M.W (varWt K e) f ∈ (Struct38 A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := mem_struct_one_iff.1 hf
  refine mem_struct_one_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : actOn M.W (varWt K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, actOn_varWt_eq_sum, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, oneComap_le_oneComap (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [actOn_varWt_eq_sum]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [oneComap_le_oneComap (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [actOn_varWt_eq_add, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem dimOf_struct_add_one (e : ℕ) (l : ℤ) :
    dimOf (Struct38 A A' P (e + 1) l) ≤ dimOf (Val A A' P (e + 1) l) + dimOf (Struct38 A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := Struct38 A A' P (e + 1) l ⊓ LatticeSystem.Sub.pullback (ev K (e + 1)) ⊥ with eqGt5
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (actOn_eq_sum f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ LatticeSystem.Sub.pullback (varWt K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => eq_zero4 (zero f hf.1) hf.2
  have im : Z.map (varWt K e) ≤ Struct38 A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact actOn_varWt_mem_struct hA hA' hf.1 (zero f hf)
  rw [dimOf_eq_dimOf_map (ev K (e + 1)), ← eqGt5, dimOf_eq_dimOf_map (varWt K e) Z, ker, dimOf_bot_sub_eq, add_zero]
  exact add_le_add le_rfl (dimOf_le_dimOf2 im)

theorem dimOf_struct_add_le {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    dimOf (Struct38 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, dimOf (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [struct_eq_bot h, dimOf_bot_sub_eq]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (dimOf_struct_add_one hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end CoreLib.ModP.NSMapEndLe
