module

public import Arithmetic.CoreLib.CastMat
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open LatticeSystem LatticeSystem.Sub

omit [Fintype κ] in
theorem existsEq_iff_exists_matrix_mul_eq_one [DecidableEq κ] {t : Matrix κ ι R} : ExistsEq t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem existsEq_eqOne {f : κ → ι} (hf : Function.Injective f) : ExistsEq (eqOneZeroTheoremCommRing R f) := by
  classical
  exact ⟨(eqOneZeroTheoremCommRing R f).transpose, fun j j' => by rw [eqOne_mul_eqOne_transpose hf, Matrix.one_apply]⟩

theorem existsEq_fromCols_one_matrix2 [DecidableEq κ] (t : Matrix κ ι R) : ExistsEq (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  existsEq_iff_exists_matrix_mul_eq_one.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem LatticeSystem.Sub.pow_map_eq_pow {M : LatticeSystem.{u} R} {t : Matrix κ ι R} (h : ExistsEq t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := existsEq_iff_exists_matrix_mul_eq_one.1 h
  exact pow_map_eq_pow2 hs U

namespace AbsGenUnit

def absGenEq (f : A → B) : ∀ {ι : Type} [Fintype ι], AbsGenUnit R A ι → AbsGenUnit R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @AbsGenUnit.oplus _ _ _ _ _ _ _ e e' => .oplus (e.absGenEq f) (e'.absGenEq f)
  | _, _, @AbsGenUnit.map _ _ _ _ _ _ _ t h e => .map t h (e.absGenEq f)
  | _, _, @AbsGenUnit.fn60 _ _ _ _ _ _ _ t e e' => .fn60 t (e.absGenEq f) (e'.absGenEq f)

variable {M : LatticeSystem.{u} R}

theorem absGen_eval_eq_eval (f : A → B) (U : B → M.Sub Unit) (e : AbsGenUnit R A ι) : (e.absGenEq f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | oplus e e' ih ih' => simp only [absGenEq, eval, ih, ih']
  | map t h e ih => simp only [absGenEq, eval, ih]
  | fn60 t e e' ih ih' => simp only [absGenEq, eval, ih, ih']

theorem eval_le_eval {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : AbsGenUnit R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | oplus e e' ih ih' => exact oplus_le_oplus ih ih'
  | map t _ e ih => exact map_le_map2 t ih
  | fn60 t e e' ih ih' => exact inf_le_inf ih (aux293 t ih')

theorem eval_eq_gt_eq_pow (V : M.Sub Unit) (e : AbsGenUnit R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (pow_unit_eq2 V).symm
  | oplus e e' ih ih' => rw [eval, ih, ih', pow_eq_pow_oplus_pow]
  | map t h e ih => rw [eval, ih, pow_map_eq_pow h]
  | fn60 t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (map_le_iff_le_pullback.1 (pow_map_le_pow t V))]

theorem nonempty_absGen (a : A) (ι : Type) [Fintype ι] : Nonempty (AbsGenUnit R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (AbsGenUnit R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (existsEq_eqOne e.symm.injective)⟩
  · exact ⟨(AbsGenUnit.gen a).map _ (existsEq_eqOne (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.oplus (.gen a)).map _ (existsEq_eqOne (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem aux416 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : AbsGenUnit R A ι, ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := nonempty_absGen (R := R) a ι
  exact ⟨e.absGenEq fun _ => a, fun M U => by rw [absGen_eval_eq_eval]; exact eval_eq_gt_eq_pow (U a) e⟩

theorem rel_eval_le_map (e : AbsGenUnit R A ι) : ∃ l : List A, ∀ (M : LatticeSystemRelFintypeSubImp.{u} R) (U V : A → M.toLatticeSystem.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | oplus e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.rel_oplus_eq_rel]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.rel_le_rel6 t _ _).trans (h M U V)⟩
  | fn60 t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.rel_le_rel_add_rel3 _ _ _ _).trans (add_le_add (h M U V) ((M.rel_pullback_le_rel t _ _).trans (h' M U V)))

variable {M : LatticeSystemRelFintypeSubImp.{u} R}

theorem rel_eval_ne {U V : A → M.toLatticeSystem.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : AbsGenUnit R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.rel_eval_le_map
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem eq_gt_eval_eq {α : Type} {l : Filter α} {U V : α → A → M.toLatticeSystem.Sub Unit}
    (h : ∀ a, M.Eq7 l (fun x => U x a) fun x => V x a) (e : AbsGenUnit R A ι) :
    M.Eq7 l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.rel_eval_le_map
  refine .aux244 ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem pow_le_eval {M : LatticeSystem.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : AbsGenUnit R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (pow_unit_eq2 _).trans_le hx
  | oplus e e' ih ih' => exact (ih.and ih').mono fun x hx => (pow_eq_pow_oplus_pow _).trans_le (oplus_le_oplus hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (pow_map_eq_pow ht _).symm.trans_le (map_le_map2 t hx)
  | fn60 t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((map_le_iff_le_pullback.1 (pow_map_le_pow t _)).trans (aux293 t hx.2))
end AbsGenUnit

theorem LatticeSystemRelFintypeSubImp.rel_map_fromRows_pow (M : LatticeSystemRelFintypeSubImp.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : ExistsEq (Matrix.fromRows k p)) {P : M.toLatticeSystem.Sub ι} {V : M.toLatticeSystem.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ pullback k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (pow_map_eq_pow h V).symm.trans_le (map_le_map2 _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (eqOneZeroTheoremCommRing R Sum.inl) = P.map k := by
    rw [Sub.map_eq_map_mul, eqOne_mul_eq_submatrix]; rfl
  have h6 : P.map (Matrix.fromRows k p) ⊓ pullback (eqOneZeroTheoremCommRing R Sum.inl) ⊥ =
      ((P ⊓ pullback k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← pullback_map_eq_map, Sub.pullback_eq_pullback_mul, eqOne_mul_eq_submatrix, Sub.map_eq_map_mul, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine eq213 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [actOn_fromRows_eq_elim, actOn_fromRows_eq_elim, actOn_zero_eq_zero, show actOn M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel_eq_rel_map (eqOneZeroTheoremCommRing R Sum.inl) hle, hfst, pow_map_eq_pow (existsEq_eqOne Sum.inl_injective), h6,
    M.rel_map_eq_rel_pullback (Matrix.fromRows 0 1), pow_pullback_eq_pow hsplit]

end CoreLib
