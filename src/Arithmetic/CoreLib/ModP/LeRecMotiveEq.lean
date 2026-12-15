module

public import Arithmetic.CoreLib.ModP.NonemptyClsFintype

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSClsFintypeEq
open MetricCone Convexity
variable {K : Type} [Field K] {G : Type} [Group G]

theorem ici_mem_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section FintypeSubImp
variable {O : ℕ → Struct25 K G} (d : ∀ n, FintypeSubApp (O n).a (O (n + 1)).a)
def fn213 {n m : ℕ} (h : n ≤ m) : FintypeSubApp (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => FintypeSubApp (O n).a (O m).a) (HomTov747052DimOf.aux37 _).eq54 (fun k _ D => D.trans (d k)) h
theorem le_refl_unit_eq (n : ℕ) (x) : (fn213 d (le_refl n)).unit2 x = x := by
  rw [fn213, Nat.leRec_self]; rfl
theorem trans_le_succ_unit_eq {n m : ℕ} (h : n ≤ m) (x) :
    (fn213 d (h.trans m.le_succ)).unit2 x = (d m).unit2 ((fn213 d h).unit2 x) := by
  rw [fn213, Nat.leRec_succ (h1 := h)]; rfl
theorem eq_unit2 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).unit2 (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (fn213 d h).unit2 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [le_refl_unit_eq]
  | succ m h ih => rw [trans_le_succ_unit_eq d h, ← ih, hx m h]
theorem trans_unit_eq_unit2 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (fn213 d (n.le_succ.trans h)).unit2 x = (fn213 d h).unit2 ((d n).unit2 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [le_refl_unit_eq, trans_le_succ_unit_eq d (le_refl n), le_refl_unit_eq]
  | succ m h ih => rw [trans_le_succ_unit_eq d h, ← ih, trans_le_succ_unit_eq d (n.le_succ.trans h)]
end FintypeSubImp

theorem eq_of_exists6 (O : ℕ → Struct25 K G) (d : ∀ n, FintypeSubApp (O n).a (O (n + 1)).a) :
    ∃ (Ω : Struct25 K G) (l : ∀ n, FintypeSubApp (O n).a Ω.a), (∀ n x, (l (n + 1)).unit2 ((d n).unit2 x) = (l n).unit2 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).unit2 (x m) ∧ y (m + 1) = (d m).unit2 (y m) ∧ inner_ (x m) (y m) = t) →
        inner_ ((l n).unit2 (x n)) ((l n).unit2 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := nonempty_clsFintype (hyperfilter ℕ) O
  choose l hl using fun n => U.pred_and_unit_eq_of_exists_fintypeSub (ici_mem_hyperfilter n) fun m (h : n ≤ m) => fn213 d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := aux290 (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (fn213 d h).unit2 x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (trans_unit_eq_unit2 d h x)).2
  · obtain ⟨x2, ex⟩ := hl n (x n) x fun m => eq_unit2 d fun k hk => (h k hk).1
    obtain ⟨ty, h6⟩ := hl n (y n) y fun m => eq_unit2 d fun k hk => (h k hk).2.1
    rw [ex, h6]
    refine tendsto_nhds_unique (U.toClsFintypeSub.tendsto_eq_gt_inner__inner_ (fun m => (O m).one) x2 ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem_hyperfilter n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → Struct62 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def leRecMotiveEq {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.aux37 _) (fun k _ D => D.trans (E k)) h
theorem leRec_le_refl_eq_aux (n : ℕ) : leRecMotiveEq E (le_refl n) = Ext.aux37 _ := Nat.leRec_self _ _
theorem leRec_trans_le_succ_eq {n m : ℕ} (h : n ≤ m) : leRecMotiveEq E (h.trans m.le_succ) = (leRecMotiveEq E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem leRec_trans_eq_trans {n m : ℕ} (h : n + 1 ≤ m) : leRecMotiveEq E (n.le_succ.trans h) = (E n).trans (leRecMotiveEq E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [leRec_le_refl_eq_aux, leRec_trans_le_succ_eq E (le_refl n), leRec_le_refl_eq_aux]; rfl
  | succ m h ih => rw [leRec_trans_le_succ_eq E h, leRec_trans_le_succ_eq E (n.le_succ.trans h), ih]; rfl
end Ext

theorem ext_fintype_add_one_app_eq_app (S : ℕ → Struct62 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : Struct62 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := nonempty_clsFintype (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := nonempty_clsFintype (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, eq53, unit2⟩ := U.toClsFintypeSub.unit_lim_eq_lim_of_exists_fintypeSub (fun m => (S m).src.one) U'.toClsFintypeSub fun m => (S m).d.toFintypeSubImp
  have field157 : ∀ g ι [Fintype ι] A, D.eq53 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.eq53 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, eq53, FintypeSubApp.field157]
  choose j app lim using fun n => U.pred_and_unit_eq (ici_mem_hyperfilter n) fun m (h : n ≤ m) => (leRecMotiveEq E h).i
  choose j' app' lim' using fun n => U'.pred_and_unit_eq (ici_mem_hyperfilter n) fun m (h : n ≤ m) => (leRecMotiveEq E h).i'
  have comm : ∀ n x, D.unit2 ((j n).unit2 x) = (j' n).unit2 ((S n).d.unit2 x) := fun n x => by
    obtain ⟨y, hy⟩ := aux290 (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (leRecMotiveEq E h).i.unit2 x
    obtain ⟨isValidImpAbsSome, e⟩ := lim n x y hy
    rw [e, unit2 y isValidImpAbsSome]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (leRecMotiveEq E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, field157⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := aux290 (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (leRecMotiveEq E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), leRec_trans_eq_trans E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := aux290 (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (leRecMotiveEq E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), leRec_trans_eq_trans E h]; rfl).trans
      (app' n ι A T hT).symm

end CoreLib.ModP.NSClsFintypeEq
