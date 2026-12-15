module

public import Arithmetic.CoreLib.Networks.BlankDefSplit

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS.Struct50
open Flat (halfPerimeter)
variable {H : ImpImp} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def mulDiv (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem zero_lt_mulDiv (R G : ℝ) : 0 < mulDiv R G := Real.exp_pos _

theorem exp_halfPerimeter_elim_theoremDecidable {Q : Type} [Fintype Q] (q : Q → Plane) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((halfPerimeter (Sum.elim (fun v : theoremDecidableEqMem H.L => H.fam h s v) q) - halfPerimeter fun v : theoremDecidableEqMem H.L => H.fam h s v) *
      Real.log (Fintype.card Bool) / G) ≤ mulDiv R G := by
  have h1 : halfPerimeter (Sum.elim (fun v : theoremDecidableEqMem H.L => H.fam h s v) q) ≤ h + Real.pi * R := by
    refine halfPerimeter_le_add_mul _ hh hR ?_
    rintro (⟨v, fn94⟩ | p)
    · simp only [theoremDecidableEqMem, mem_insert, mem_singleton] at fn94
      rcases fn94 with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.le_halfPerimeter_theoremDecidable_eq hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [mulDiv, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def eqGtEqRecEqGt (P : Struct50 H K') (Z : Struct50 H K) (h s : ℝ) : Network :=
  ((eqGt17 H K ⊞ Z).eqRecEqZ h s).eqGtAddEqZero .o fun x => (eq35 P h (fn225 (eqGt17 H K) Z h s .o x)).fn243 F

theorem ne_zero28 {P : Struct50 H K'} (hP : (P.eqRecEqZ h h).T ≠ 0) : ∀ m, (eq35 P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [ne_zero8, hP]

theorem eqEq_le_eqGt_mul {P : Struct50 H K'} (hP : (P.eqRecEqZ h h).T ≠ 0) (Z : Struct50 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.eqEq7 K ⊞ Z).ex F h s G ≤ (eqGtEqRecEqGt F P Z h s).ex F G * mulDiv R G := by
  have h1 := ((Network.aux403 ((P.eqEq7 K ⊞ Z).eqRecEqZ h s) .o (fn225 (P.eqEq7 K) Z h s .o) H.d).trans
    (eqEq_eqGt_and_eqGt P Z h s).1).le257 F hG
  have h2 := Network.eqRec_le_eqGt_eq_gt_mul_exp F ((eqGt17 H K ⊞ Z).eqRecEqZ h s) (theoremDecidableEqMem H.L) (fn225 (eqGt17 H K) Z h s) (eqRec_neZero_theoremDecidable _ _ h s) mem_theoremDecidable
    (eq35 P h) (ne_zero28 hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (exp_halfPerimeter_elim_theoremDecidable _ hG hh hR ?_) (Network.zero_le14 F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem eqGt_le_eqEq_mul {P : Struct50 H K'} (hP : (P.eqRecEqZ h h).T ≠ 0) (Z : Struct50 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (eqGtEqRecEqGt F P Z h s).ex F G ≤ (P.eqEq7 K ⊞ Z).ex F h s G * mulDiv R G := by
  have h1 := Network.eqGt_eq_gt_le F ((eqGt17 H K ⊞ Z).eqRecEqZ h s) .o (fn225 (eqGt17 H K) Z h s .o) (eq35 P h) (ne_zero28 hP) hG
  have h2 := Network.le_mul_exp_halfPerimeter F ((P.eqEq7 K ⊞ Z).eqRecEqZ h s) (theoremDecidableEqMem H.L) (fn225 (P.eqEq7 K) Z h s) (eqRec_neZero_theoremDecidable _ _ h s) mem_theoremDecidable H.d hG
  exact h1.trans (((eqEq_eqGt_and_eqGt P Z h s).2.le257 F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (exp_halfPerimeter_elim_theoremDecidable _ hG hh hR fun l => .inl (hd l)) (Network.zero_le14 F _ _))))

theorem eqGt30 {P : Struct50 H K'} {P' : Struct50 H K''} (fn94 : (P.eqRecEqZ h h).fn243 F ≤ (P'.eqRecEqZ h h).fn243 F) (Z : Struct50 H K) :
    (eqGtEqRecEqGt F P Z h s).Eq16 (eqGtEqRecEqGt F P' Z h s) := by
  refine aux248 id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => eqGt_eq_add ((eqGt17 H K ⊞ Z).eqRecEqZ h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := NS3.eq_recDef x
  rcases a with a | a
  exacts [fn94, le_rfl]

theorem mulDiv_pow_eqEq {P : Struct50 H K'} {P' : Struct50 H K''} (hP : (P.eqRecEqZ h h).T ≠ 0) (fn94 : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (mulDiv R G ^ 2) (P.eqEq7 K) (P'.eqEq7 K) := by
  intro Z
  have hP' : (P'.eqRecEqZ h h).T ≠ 0 := fun h0 => (Network.aux237 F h hP).not_ge (fn94.trans_eq (ite_eq_left h0))
  have hv' : (P.eqRecEqZ h h).fn243 F ≤ (P'.eqRecEqZ h h).fn243 F := by
    rwa [ex, ex, Network.ex, Network.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at fn94
  have h1 := eqEq_le_eqGt_mul F (s := s) hP Z hG hh.le hR hd
  have h2 := ((eqGt30 F (s := s) hv' Z).le257 F hG).trans (eqGt_le_eqEq_mul F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (zero_lt_mulDiv R G).le).trans_eq ?_)
  ring

end CoreLib.Networks.NS.Struct50
