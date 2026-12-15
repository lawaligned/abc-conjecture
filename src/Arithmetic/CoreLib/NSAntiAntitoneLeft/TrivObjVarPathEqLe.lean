module

public import Arithmetic.CoreLib.VarPath.FinsetImpPos
public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

noncomputable section
namespace CoreLib.NSAntiAntitoneLeft
open NeZeroImp VarPath
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' D : Finset N} {x x' : VarPath N} {Y Y' Z : VarT N}

private def fn199 (I : Finset N) (a b : Sample N) : Sample N := fun n => if n ∈ I then b n else a n

private theorem ofCoords3 (a b : Sample N) : ofCoords I (fn199 I a b) b := ofCoords_iff_mem_eq.2 fun _ hn => ite_eq_left hn
private theorem offPart2 (a b : Sample N) : offPart I a (fn199 I a b) := offPart_iff_not_mem_eq.2 fun _ hn => (ite_eq_right hn).symm

theorem offPart_le_ofCoords (hd : Disjoint I D) : offPart I ≤ ofCoords D :=
  fun _ _ e => ofCoords_iff_mem_eq.2 fun n hn => offPart_iff_not_mem_eq.1 e n (Finset.disjoint_right.1 hd hn)

theorem ofCoords_offPart_eq_bot : ofCoords I ⊓ offPart I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [ofCoords_iff_mem_eq.1 e.1 n hn, offPart_iff_not_mem_eq.1 e.2 n hn]

theorem offPart_ofCoords_eq (h : Y.Supported I) : Y ⊓ offPart I ⊔ ofCoords I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ offPart I) a (fn199 I a b) := ⟨Y.trans e (Y.symm (h (ofCoords3 a b))), offPart2 a b⟩
  exact (Y ⊓ offPart I ⊔ ofCoords I).trans (le_sup_left (a := Y ⊓ offPart I) h₁) (le_sup_right (b := ofCoords I) (ofCoords3 a b))

theorem le241 (hY : Y.Supported I) (eqGt5 : Z.Supported I) (hd : Disjoint I D) (h : Y ⊓ ofCoords D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (ofCoords3 a b))), offPart_le_ofCoords hd (offPart2 a b)⟩) (eqGt5 (ofCoords3 a b))

theorem supported4 (x : VarPath N) (I : Finset N) (t : ℝ) : (x.fn70 I t).Supported I := le_sup_right

theorem monotone16 (h : x.Tame I) : Monotone (x.fn70 I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem eq440 (h : x.Tame I) {t : ℝ} (ht : 0 < t) : x.fn70 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem lift_eq_sub (ϱ t : ℝ) : (x.lift ϱ I).fn70 I t = x.fn70 I (t - ϱ) := by
  rw [VarPath.fn70, VarPath.lift]
  split_ifs
  exacts [offPart_ofCoords_eq (supported4 x I _), sup_eq_left.2 (supported4 x I _)]

theorem eq_le_zero_ofCoords (h : Y.Supported I) (t : ℝ) : (F Y).fn70 I t = if t ≤ 0 then ofCoords I else if t ≤ 1 then Y else ⊤ := by
  rw [VarPath.fn70, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem trivObj_varPath_eq_le (t : ℝ) : (trivObj : VarPath N).fn70 I t = if t ≤ 0 then ofCoords I else ⊤ := by
  rw [trivObj, eq_le_zero_ofCoords le_top, ite_self]

theorem ofCoords_eq_le_one (t : ℝ) : (F (ofCoords I)).fn70 I t = if t ≤ 1 then ofCoords I else ⊤ := by
  rw [eq_le_zero_ofCoords le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem leSub_top_eq_le (t : ℝ) : (leSubOne ⊤ I).fn70 I t = if t ≤ -1 then ofCoords I else ⊤ := by
  rw [VarPath.fn70, leSubOne]
  split_ifs
  exacts [bot_sup_eq _, offPart_ofCoords_eq le_top, top_sup_eq _]

theorem move_eq_move4 {g : Equiv.Perm (Sample N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).fn70 I t = (x.fn70 I t).move g := by
  rw [VarPath.fn70, VarPath.fn70, VarT.move_eq_move3, hg.ofCoords_move_eq_ofCoords_move.1]
  rfl

theorem add_union_eq (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').fn70 (I ∪ I') t = x.fn70 I t ⊓ x'.fn70 I' t := by
  have le : ofCoords (I ∪ I') ≤ x.fn70 I t ⊓ x'.fn70 I' t :=
    le_inf ((ofCoords_le_ofCoords2 Finset.subset_union_left).trans (supported4 x I t))
      ((ofCoords_le_ofCoords2 Finset.subset_union_right).trans (supported4 x' I' t))
  rw [VarPath.fn70, VarPath.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((offPart_le_ofCoords hd).trans (supported4 x' I' t))
    · exact inf_le_right.trans ((offPart_le_ofCoords hd.symm).trans (supported4 x I t))
    ·
      have h₁ : (x.fn70 I t ⊓ offPart I) a (fn199 I a b) :=
        ⟨(x.fn70 I t).trans e.1 ((x.fn70 I t).symm (supported4 x I t (ofCoords3 a b))), offPart2 a b⟩
      have h₂ : (x'.fn70 I' t ⊓ offPart I') (fn199 I a b) (fn199 I' (fn199 I a b) b) :=
        ⟨(x'.fn70 I' t).trans ((x'.fn70 I' t).symm (supported4 x' I' t (offPart_le_ofCoords hd (offPart2 a b))))
          ((x'.fn70 I' t).trans e.2 ((x'.fn70 I' t).symm (supported4 x' I' t (ofCoords3 _ b)))), offPart2 _ b⟩
      have h₃ : ofCoords (I ∪ I') (fn199 I' (fn199 I a b) b) b := ofCoords_iff_mem_eq.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [fn199, hn]
      exact Setoid.trans' _ (le_sup_left (b := ofCoords (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.fn70 I' t ⊓ offPart I') h₁) (le_sup_right (a := x.fn70 I t ⊓ offPart I) h₂)))
        (le_sup_right (b := ofCoords (I ∪ I')) h₃)
  · rw [← eq440 h (not_le.1 ht), ← eq440 h' (not_le.1 ht), sup_eq_left.2 le]

theorem union_eq_trivObj_varPath (h : x.Tame I) (hd : Disjoint I D) (t : ℝ) :
    x.fn70 (I ∪ D) t = x.fn70 I t ⊓ (trivObj : VarPath N).fn70 D t := by
  rw [← add_union_eq h VarPath.trivObj_varPath_tame hd, add_trivObj_eq]

theorem le_ofCoords_top_or (hY : Y.Supported I) (p : Prop) [Decidable p] :
    Y ≤ (if p then ofCoords I else ⊤) ∨ (if p then ofCoords I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end CoreLib.NSAntiAntitoneLeft
