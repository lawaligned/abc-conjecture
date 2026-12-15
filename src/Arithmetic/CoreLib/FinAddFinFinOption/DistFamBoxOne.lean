module

public import Arithmetic.CoreLib.FinAddFinFinOption.DistFamLe

@[expose] public section

open Finset

namespace CoreLib

namespace finAddFinFinOption

namespace NSPred11

variable {g κ h s : ℕ}

def one2 (e : Pred58 g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def eqEq16 (e : LabelledNetwork κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def eq5 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem mem_iff2 {p : ℤ × ℤ} :
    p ∈ eq5 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [eq5, mem_Icc, Prod.le_def]

theorem dist_fam_le_mul {p q : ℤ × ℤ} (hp : p ∈ eq5 κ) (hq : q ∈ eq5 κ) :
    dist (fam p) (fam q) ≤ 4 * κ := by
  rw [mem_iff2] at hp hq
  have := dist_fam_le (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem eqEq_mem (e : LabelledNetwork κ) : eqEq16 e ∈ eq5 κ := by
  have := e.2.2.2
  simp only [mem_iff2, eqEq16]
  split_ifs <;> omega

theorem dist3 (i : Fin 2) (j : Fin κ) : dist (fam (eqEq16 (i, true, j))) (fam (eqEq16 (i, false, j))) = κ := by
  refine dist_fam_eq ?_ ?_
  · simp [eqEq16]
  · simp only [eqEq16, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem box_one_mem (hs : s < h) (e : Pred58 (κ * h)) : box h s (one2 e) ∈ eq5 κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [mem_iff2]
  refine ⟨⟨le113 hh ?_, le113 hh ?_⟩, le81 hs ?_, le81 hs ?_⟩ <;> simp only [one2, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem aux358 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |eq22 h s t - m| ≤ 1 := by
  have h6 : m ≤ eq22 h s t := le113 (by omega) h₁
  have h8 : eq22 h s t ≤ m + 1 := le81 hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem dist_fam_box_one (hs : s < h) (e : LabelledNetwork (κ * h)) :
    dist (fam (box h s (one2 (oneLastZero e)))) (fam (eqEq16 (oneDivNatDef e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have h6 : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have h8 : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, h9, hbase⟩ : ∃ a : ℤ,
      one2 (oneLastZero (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      eqEq16 (oneDivNatDef (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [one2, oneLastZero], rfl⟩
  have := dist_fam_le (p := box h s (one2 (oneLastZero (i, c, j)))) (q := eqEq16 (oneDivNatDef (i, c, j))) (m := 1)
    (aux358 hs ?_ ?_) (aux358 hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [h9, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end NSPred11

end finAddFinFinOption

end CoreLib
