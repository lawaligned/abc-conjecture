module

public import Arithmetic.CoreLib.Networks.InlFalseSection

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAlong2

variable (F : Flat) {A B ι : Type}

open Classical in
theorem eq_gt_loc_option [Fintype ι] (E : LabelledNetwork B) :
    (LabelledNetwork.fn170 fun _ : ι => E).Loc (E.fn225 Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.fn225 (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.fn225 (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (LabelledNetwork.fn170 fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = LabelledNetwork.eqEq (fun _ => E) i y := (LabelledNetwork.eq_eqEq_iff_none _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine LabelledNetwork.Loc.loc5 (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (eq_gt_mem_closureAbs4 (LabelledNetwork.fn170 fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, LabelledNetwork.eq_sum_eq_eqEq_one_mul_one]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_eq_mul_eq2 _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((and_eq_mul _ _).symm.trans (congrArg fn126 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (ne_zero_iff2.1 h).trans (hφ _ _)
    exact ((LabelledNetwork.eqEq_eq2 (a := fun _ => E) y).trans (LabelledNetwork.eq_gt_inl E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem piProd_mul_piProd_eq {n : ℕ} (e : Fin (n + 1) → LabelledNetwork A) (i : Fin (n + 1)) :
    (LabelledNetwork.piProd e).Eq16 (((e i).mul (LabelledNetwork.piProd fun p => e (i.succAbove p))).pullback (split i)) := by
  refine (LabelledNetwork.Loc.loc9 (e := LabelledNetwork.piProd e) (e' := ((e i).mul (LabelledNetwork.piProd fun p => e (i.succAbove p))).pullback (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (eq_gt_mem_closureAbs3 1)
    (fun ω z => ?_) fun _ z _ => ?_).aux23 ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((LabelledNetwork.mul_eq_gt_inl_add_eq_gt (e i) (LabelledNetwork.piProd fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (LabelledNetwork.piProd_eq_sum_eq_gt ..)).trans ((LabelledNetwork.piProd_eq_sum_eq_gt e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : LabelledNetwork A) (n : ℕ) (l : ℝ)

open Classical in
abbrev along (i : Fin (n + 1)) : LabelledNetwork (Fin (n + 1) → A) := LabelledNetwork.piProd fun p => if p = i then LabelledNetwork.eqEq8 A else c

abbrev eqEqMulPiProd : LabelledNetwork (A × (Fin n → A)) := (LabelledNetwork.eqEq8 A).mul (LabelledNetwork.piProd fun _ : Fin n => c)

theorem along_eqEq_pullback_split (i : Fin (n + 1)) : (along c n i).Eq16 ((eqEqMulPiProd c n).pullback (split i)) := by
  classical
  have h := piProd_mul_piProd_eq (fun p => if p = i then LabelledNetwork.eqEq8 A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem along_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (along c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then LabelledNetwork.eqEq8 A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact eqEq_ne_zero3.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : Network :=
  eqGt20 l (fun _ : Unit => LabelledNetwork.piProd fun _ : Fin (n + 1) => LabelledNetwork.eqEq8 A) (along c n) fun _ _ => 1

theorem row_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (paired l (LabelledNetwork.eqEq8 _) (along c n 0)).T ≠ 0 := eqGt_eqEq_ne_zero l (along_ne_zero c n hc 0)
  have h₂ := ((paired2 (LabelledNetwork.piProd_eq_gt_eqEq fun _ : Fin (n + 1) => A).2 (LabelledNetwork.Eq16.aux37 _)).trans
    (paired_eqGt_single_one (fun _ : Unit => LabelledNetwork.piProd fun _ : Fin (n + 1) => LabelledNetwork.eqEq8 A) (along c n) () 0)).ne_zero14 h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((eqGt_eq _ _ _ _ z).symm.trans_ne hz)⟩

abbrev optionEqGt : LabelledNetwork (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((eqEqMulPiProd c n).fn225 Prod.snd Prod.fst fun o : Option (eqEqMulPiProd c n).L => o.elim 0 (eqEqMulPiProd c n).d).pullback
    fun ω => (ω.1, split ω.1 ω.2)

abbrev eqEqOptionEqEq : Network := eqEqEq l (LabelledNetwork.eqEq8 _) (optionEqGt c n) fun β α => fn126 (β = α.2)

open Classical in
theorem eqEq_unit_eq_gt_eq_gt_eq [Fintype ι] [Fintype B] (t : LabelledNetwork B) (U : LabelledNetwork (ι × B)) :
    (eqEqEq l (LabelledNetwork.fn170 fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).Eq16
      (eqEqEq l t U fun β α => fn126 (β = α.2)) := by
  rw [← eqEq_pullback_eq_eqEq l (LabelledNetwork.fn170 fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => fn126 (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (eqEq_pred_eqEq (LabelledNetwork.pullback_loc (fun _ : Unit => t) ()) (LabelledNetwork.Loc.aux37 U) _).aux23

theorem row_eqEq_sub_mul : (row c n l).Eq16
    ((eqEqOptionEqEq c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (LabelledNetwork.fn170 fun i : Fin (n + 1) => (eqEqMulPiProd c n).pullback (split i)).Loc (optionEqGt c n) :=
    (eq_gt_loc_option (eqEqMulPiProd c n)).pullback fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (eqGt38 (fun _ => (LabelledNetwork.piProd_eq_gt_eqEq fun _ : Fin (n + 1) => A).1) (along_eqEq_pullback_split c n) _).trans
    (Network.Eq16.up ((eqEq_pred_eqEq (LabelledNetwork.Loc.aux37 _) h _).aux23.trans (eqEq_unit_eq_gt_eq_gt_eq l _ _)) _)

abbrev symEqEqZero : Network := (sym c (LabelledNetwork.eqEq8 A) n l 0).eq60 (M := Fin (n + 1)) (inlFalseSection c (LabelledNetwork.eqEq8 A) n l 0)
  (fun i => i) (eqEqMulPiProd c n).d

theorem eqEq_symEq : (eqEqOptionEqEq c n l).Eq16 (symEqEqZero c n l) := by
  let ψ (z : ∀ v, (eqEqOptionEqEq c n l).X v) : ∀ v, (sym c (LabelledNetwork.eqEq8 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine aux248 (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (eqEqMulPiProd c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (optionEqGt c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, fn126 (β = α.2) * fn126 (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (eqEq_eq8 ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, sum_eq_mul_eq, sum_eq_mul_eq2]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (eq_zero85 fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((zero_eq_mul3 _).trans (congrArg₂ (· * ·) (congrArg fn126 (propext ?_)) (sym_eq_top_mul _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((eqEq_eq_add_eq ..).trans ((congrArg₂ (· + ·) (eqEq_eq_zero2 _) (LabelledNetwork.eq_gt_inl ..)).trans ((zero_add _).trans
      ((LabelledNetwork.mul_eq_gt_inl_add_eq_gt ..).trans ((congrArg _ (LabelledNetwork.piProd_eq_sum_eq_gt ..)).trans (Eq.symm ?_)))))).le
    exact (Network.eq395 ..).trans (sym_eq_add_sum _)

variable {c} in
theorem row_add_mul_add [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.field23 ≤ R) :
    (row c n l).fn243 F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (LabelledNetwork.eqEq8 A) n l 0).fn243 F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.zero_le_field2.trans hR
  have h₁ := ((row_eqEq_sub_mul c n l).trans ((eqEq_symEq c n l).up _)).le276 F (row_ne_zero c n l hc)
  have h₂ := le_add_mul_log_card F (M := Fin (n + 1)) (sym c (LabelledNetwork.eqEq8 A) n l 0) (sym_ne_zero n l 0 hc eqEq_ne_zero3)
    (inlFalseSection c (LabelledNetwork.eqEq8 A) n l 0) (fun i => i) (eqEqMulPiProd c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_field v).trans hR)])
  rw [Network.eq_add5, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end CoreLib.Networks.NSAlong2
