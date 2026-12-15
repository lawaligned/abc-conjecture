module

public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def MapEndLeSub (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop := ∀ j, (P j).mapEnd f ≤ P (j - n)

namespace MapEndLeSub
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem mono (anti : Antitone P) (h : MapEndLeSub P m f) (hmn : m ≤ n) : MapEndLeSub P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one_one : MapEndLeSub P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem trivObj : MapEndLeSub P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : MapEndLeSub P n f) (hg : MapEndLeSub P n g) : MapEndLeSub P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : MapEndLeSub P n f) : MapEndLeSub P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : MapEndLeSub P m f) (hg : MapEndLeSub P n g) : MapEndLeSub P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end MapEndLeSub

variable (G : ImpIdemMulEqNe M) {P : ℤ → M.Sub Unit}

theorem mapEnd_aux_sum_mem {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, MapEndLeSub P n (G.aux43 (f a))) :
    MapEndLeSub P n (G.aux43 (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => MapEndLeSub P n (G.aux43 g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.aux_add_eq_aux2]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.aux_smul_eq_smul, zero_smul]; exact MapEndLeSub.trivObj

theorem mulAdd_zero_eq_one (a b : ℤ) : mulAddModP K a b 0 = 1 := by
  funext i; simp [mulAddModP]

theorem mulAdd_sub_one_add_one_add_one (n : ℕ) : mulAddModP K (-1) 0 (n + 1) = mulAddModP K (-1) (-1) n + mulAddModP K (-1) (-1) (n + 1) := by
  funext i
  simp only [mulAddModP, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem mulAdd_one_add_one (n : ℕ) : mulAddModP K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), mulAddModP K 1 1 a * mulAddModP K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [mulAddModP, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem mapEnd_aux_mulAdd_sub_one_zero (anti : Antitone P) (h : ∀ n, MapEndLeSub P n (G.aux43 (mulAddModP K (-1) (-1) n))) (n : ℕ) :
    MapEndLeSub P n (G.aux43 (mulAddModP K (-1) 0 n)) := by
  cases n with
  | zero => rw [mulAdd_zero_eq_one, G.aux_one_eq_one2]; exact MapEndLeSub.one_one
  | succ n => rw [mulAdd_sub_one_add_one_add_one, G.aux_add_eq_aux2]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem mapEnd_aux_mulAdd_one (h : ∀ n, MapEndLeSub P n (G.aux43 (mulAddModP K (-1) (-1) n))) (n : ℕ) :
    MapEndLeSub P n (G.aux43 (mulAddModP K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [mulAdd_zero_eq_one, G.aux_one_eq_one2]; exact MapEndLeSub.one_one
    | succ n =>
      rw [mulAdd_one_add_one, G.aux_smul_eq_smul]
      refine (mapEnd_aux_sum_mem G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.aux_mul_eq_aux_mul_aux] at this

end CoreLib.ModP.NSMapEndLe
