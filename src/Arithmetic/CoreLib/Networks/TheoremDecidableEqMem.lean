module

public import Arithmetic.CoreLib.Networks.EqRecEqZ

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS
open Flat (halfPerimeter)

def theoremDecidableEqMem (L : Type) [DecidableEq L] : Finset (NS3 L) := {.o, .z}

theorem mem_theoremDecidable {L : Type} [DecidableEq L] : NS3.o ∈ theoremDecidableEqMem L := by simp [theoremDecidableEqMem]

theorem ImpImp.le_halfPerimeter_theoremDecidable_eq (H : ImpImp) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ halfPerimeter fun v : theoremDecidableEqMem H.L => H.fam h s v :=
  (dist_zero_plane_zero_eq hh).ge.trans (dist_le_halfPerimeter (fun v : theoremDecidableEqMem H.L => H.fam h s v) ⟨.o, mem_theoremDecidable⟩ ⟨.z, by simp [theoremDecidableEqMem]⟩)

theorem ImpImp.halfPerimeter_fam_le_add (H : ImpImp) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    halfPerimeter (H.fam h s) ≤ s + Real.pi * R := by
  refine halfPerimeter_le_add_mul _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace Struct50
variable {H : ImpImp} {K : Type} [Fintype K] {A B C : Struct50 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : Struct50 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.eqRecEqZ h s).ex F G

theorem ExistsImpEq.le257 (hr : A.ExistsImpEq B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.aux23 h s).le257 F hG

open Classical in
@[reducible] def zero3 (A : Struct50 H K) (p : A.O → A.Z → Prop) : Struct50 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem zero_eq_gt_add (A : Struct50 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.zero3 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.eqRecEqZ h s).X v → ℕ := NS3.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.eqRecEqZ h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [NS3.sum_eq]
    simp [g]
  have := (eqDef_eq_gt_sum_eq_zero_sum (A.eqRecEqZ h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).le257 F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.eqRecEqZ h s).eqDefEqField T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def fn225 (A B : Struct50 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).eqRecEqZ h s).X v → Bool :=
  NS3.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem eqRec_neZero_theoremDecidable (A B : Struct50 H K) (h s : ℝ) : ((A ⊞ B).eqRecEqZ h s).NeZeroImpMemEq (theoremDecidableEqMem H.L) (fn225 A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := NS3.eq_recDef x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v fn94
  simp only [theoremDecidableEqMem, mem_insert, mem_singleton] at hu fn94
  rcases hu with rfl | rfl <;> rcases fn94 with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem existsImp_zero_eq_gt_isLeft_eq_true (A B : Struct50 H K) : A.ExistsImpEq ((A ⊞ B).zero3 fun a _ => a.isLeft = true) :=
  .existsImp .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem existsImp_zero_eq_gt (A B : Struct50 H K) : B.ExistsImpEq ((A ⊞ B).zero3 fun a _ => a.isLeft = false) :=
  .existsImp .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem zero_eq_gt_isLeft_eq_true_existsImp (A B : Struct50 H K) : ((A ⊞ B).zero3 fun a _ => a.isLeft = true).ExistsImpEq A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem zero_eq_gt_isLeft (A B : Struct50 H K) : ((A ⊞ B).zero3 fun a _ => a.isLeft = false).ExistsImpEq B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem le_add7 (A B : Struct50 H K) (hG : 0 < G) (hV : halfPerimeter (H.fam h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).eqRecEqZ h s).X v) → ℚ := fun c =>
    (((A ⊞ B).zero3 fun a _ => a.isLeft = c).eqRecEqZ h s).T
  have hT : ∑ c, T c = ((A ⊞ B).eqRecEqZ h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := Network.eqDef_sum_le_sum F ((A ⊞ B).eqRecEqZ h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((zero_eq_gt_isLeft_eq_true_existsImp A B).le257 F hG) ((zero_eq_gt_isLeft A B).le257 F hG))

theorem add_le9 (A B : Struct50 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := Network.sum_eqDef_eq_gt F ((A ⊞ B).eqRecEqZ h s) (theoremDecidableEqMem H.L) (fn225 A B h s) (eqRec_neZero_theoremDecidable A B h s) mem_theoremDecidable hG
    (hh.trans (H.le_halfPerimeter_theoremDecidable_eq (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((existsImp_zero_eq_gt_isLeft_eq_true A B).le257 F hG) ((existsImp_zero_eq_gt A B).le257 F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : Struct50 H K) : Prop := ∀ Z : Struct50 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem ExistsImpEq.le (hr : A.ExistsImpEq B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.aux103 Z).le257 F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.aux189 (h₁ : Le F h s G c A B) (h₂ : B.ExistsImpEq C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem ExistsImpEq.aux141 (h₁ : A.ExistsImpEq B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.aux103 (h₁ : Le F h s G c A B) (C : Struct50 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((existsImp5 A C Z).le257 F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((existsImp6 B C Z).le257 F hG) hc))

theorem Le.aux407 (h₁ : Le F h s G c A B) (C : Struct50 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (existsImp11 C A).aux141 ((h₁.aux103 C hc hG).aux189 (existsImp11 B C) hc hG) hG

end Struct50
end CoreLib.Networks.NS
