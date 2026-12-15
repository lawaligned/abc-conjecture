module

public import Arithmetic.CoreLib.ProjLine.LeWindow

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def fn47 (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem actOn_eq_sum2 {n : ℕ} (x : Fin n → M.W) : actOn M.W (fn47 K n) x () = ∑ i, x i := by
  simp only [actOn_eq_sum_smul, fn47, one_smul]

variable (c : OppositePair M) (n : ℕ) (N : ℤ)

def fn264 : M.Sub (Fin n) := window (fun m => eqGt4 c.z m ⊓ eqGt4 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ window (eqGt4 c.z) n (N + 1)) ⊓ fn264 c n N).map (fn47 K n)

def sumFinPrOf (x : Fin n → M.W) : M.W := ∑ i : Fin n, prOf c (N - i) (x i)

variable {c n N}

theorem prOf_sub_sumFin_eq (x : Fin n → M.W) (i : Fin n) : prOf c (N - i) (sumFinPrOf c n N x) = prOf c (N - i) (x i) := by
  rw [sumFinPrOf, map_sum, Finset.sum_eq_single i (fun k _ hk => prOf_eq_zero2 c (by omega) _) (by simp), prOf_eq_prOf]

theorem lead_le_lead {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  map_le_map2 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem mem_window_eqGt_add {x : Fin n → M.W} :
    x ∈ (window (eqGt4 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (eqGt4 c.z (N - i + 1)).oneComapEqGt := by
  simp only [aux384, add_sub_right_comm]

private theorem prOf_sub_eq {d : Fin n → M.W} (hd : d ∈ (fn264 c n N).1) (i : Fin n) :
    prOf c (N - i) (d i) = d i := prOf_eq2 (aux384.1 hd i).1 (aux384.1 hd i).2

private theorem fin_eq_gt_prOf (x : Fin n → M.W) : (fun i : Fin n => prOf c (N - i) (x i)) ∈ (fn264 c n N).1 :=
  aux384.2 fun _ => mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨prOf_mem_eqGt_oneComap c _ _, prOf_mem_eqGt_sub c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ window (eqGt4 c.z) n N)
include hS

theorem mem_lead_oneComap_iff {w : M.W} : w ∈ (lead c n N S).oneComapEqGt ↔ ∃ x ∈ S.1, sumFinPrOf c n N x = w := by
  simp only [lead, mem_map_oneComap_iff, actOn_eq_sum2]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← prOf_sub_eq hd' i, Pi.add_apply, map_add, mem_eqGt_oneComap_iff.1 (mem_window_eqGt_add.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨mem_one_iff_exists_mem_one_exists.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, fin_eq_gt_prOf x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (mem_window_eqGt_add.2 fun i => sub_prOf_mem_eqGt_add_one_oneComap (aux384.1 (hS hx) i))

theorem dimOf_lead_eq_dimOf : FinSystem.dimOf (lead c n N S) = FinSystem.dimOf S - FinSystem.dimOf (M := M) (S ⊓ window (eqGt4 c.z) n (N + 1)) := by
  set P := window (eqGt4 c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ fn264 c n N ⊓ Sub.pullback (fn47 K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : sumFinPrOf c n N d = 0 := by
      have := congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hd.2)) ()
      rw [actOn_eq_sum2] at this
      exact (Finset.sum_congr rfl fun i _ => prOf_sub_eq hd.1.2 i).trans this
    refine mem_bot_sub_one_iff_eq_zero.2 (funext fun i => ?_)
    rw [← prOf_sub_eq hd.1.2 i, ← prOf_sub_sumFin_eq, h₀, map_zero, Pi.zero_apply]
  have field101 : (S ⊔ P) ⊓ fn264 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    mem_bot_sub_one_iff_eq_zero.2 (funext fun i => eq_zero90 (mem_window_eqGt_add.1 hd.2 i) (aux384.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ fn264 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => prOf c (N - i) (x i)) ∈ P.1 :=
      mem_window_eqGt_add.2 fun i => sub_prOf_mem_eqGt_add_one_oneComap (aux384.1 (hS hx) i)
    refine mem_one_iff_exists_mem_one_exists.2 ⟨_, ⟨mem_one_iff_exists_mem_one_exists.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, fin_eq_gt_prOf x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := FinSystem.dimOf_eq_dimOf_map (fn47 K n) ((S ⊔ P) ⊓ fn264 c n N)
  have h₂ := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf ((S ⊔ P) ⊓ fn264 c n N) P
  have h₃ := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf S P
  rw [ker, FinSystem.dimOf_bot_sub_eq] at h₁
  rw [field101, span, FinSystem.dimOf_bot_sub_eq] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SatIsSaturatedNamespace M)

def fn108 (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (eq19 𝔟 (eqGt4 c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem dimOf_eq2 (c : OppositePair M) : FinSystem.dimOf (fn108 𝔟 g c) = 𝔟.fn262 := by
  rw [fn108, dimOf_lead_eq_dimOf (le_window2 _ _), ← dimOf_add_one_sub 𝔟 (eqGt4 c.z) hg (N := c.R) (n := 2 * c.R)
    (eqGt_eq_bot2 c.int (by omega)) (eqGt_eq_top c.int (by omega)), eq19, inf_assoc,
    inf_eq_right.2 (window_add_one_le (antitone_eqGt _) _ _), eq19]

private theorem lead_add_one_add (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (eq19 𝔟 (eqGt4 c.z) g (n + 1) (N + 1)) = lead c n N (eq19 𝔟 (eqGt4 c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, sumFinPrOf c (n + 1) (N + 1) (Fin.cons 0 x) = sumFinPrOf c n N x := fun x => by
    simp [sumFinPrOf, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [mem_one_iff_mem_oneComap, mem_one_iff_mem_oneComap, mem_lead_oneComap_iff (le_window2 _ _), mem_lead_oneComap_iff (le_window2 _ _),
    add_one_add_one 𝔟 _ hg (eqGt_eq_bot2 c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, actOn_mulMatrix_pow_one_add_one_eq, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, actOn_mulMatrix_pow_one_add_one_eq, cons]⟩

private theorem lead_add_one_eqGt (h : N - n < -c.R) :
    lead c (n + 1) N (eq19 𝔟 (eqGt4 c.z) g (n + 1) N) = lead c n N (eq19 𝔟 (eqGt4 c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, sumFinPrOf c (n + 1) N x = sumFinPrOf c n N (actOn M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [actOn_trunc_eq n.le_succ, sumFinPrOf, Fin.sum_univ_castSucc, Fin.val_last, prOf_eq_zero6 h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [mem_one_iff_mem_oneComap, mem_one_iff_mem_oneComap, mem_lead_oneComap_iff (le_window2 _ _), mem_lead_oneComap_iff (le_window2 _ _),
    ← add_one_map_trunc 𝔟 _ hg (eqGt_eq_top c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem lead_eqGt_eq (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (eq19 𝔟 (eqGt4 c.z) g n N) = fn108 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, lead_add_one_eqGt 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [fn108, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← lead_add_one_add 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end ProjLine.NSDimOfEq
end CoreLib
