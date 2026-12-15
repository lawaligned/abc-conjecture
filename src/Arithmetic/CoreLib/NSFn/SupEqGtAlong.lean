module

public import Arithmetic.CoreLib.FinSystem.EqDimOf
public import Arithmetic.CoreLib.NSFn.FintypeImpMatrixImpZero
public import Arithmetic.CoreLib.NSFn.MemUnivEqIffExists
public import Arithmetic.CoreLib.NSFn.MapEq

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace CoreLib.NSFn

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : FintypeImpMatrixImpZero R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def FintypeImpMatrix2.fn115 (w : FintypeImpMatrix2 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem FintypeImpMatrix2.le220 {w w' : FintypeImpMatrix2 R T ι} (h : w.val (univEqGt2 R) ≤ w'.val (univEqGt2 R)) : w.fn115 r ≤ w'.fn115 r := by
  obtain ⟨y, hy⟩ := eq146 w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := mem_univEq_iff_exists.1 (h (mem_univEq_iff_exists.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (actOn_zero_eq_zero y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.fromRows_le_fromRows hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def eqGtEq6 : LatticeSystem.{0} R :=
  LatticeSystem.ofData (GeneralPosition R T) (fun ι => Set.range (FintypeImpMatrix2.val (univEqGt2 R) : FintypeImpMatrix2 R T ι → _)) (botMem_eq_gt_range univEq_top_eq_top)

def fn115 (A : (eqGtEq6 R T).Sub ι) : ℝ := A.2.choose.fn115 r

theorem eq477 (A : (eqGtEq6 R T).Sub ι) (w : FintypeImpMatrix2 R T ι) (h : w.val (univEqGt2 R) = A.1) : fn115 r A = w.fn115 r :=
  le_antisymm (FintypeImpMatrix2.le220 r (A.2.choose_spec.trans h.symm).le) (FintypeImpMatrix2.le220 r (A.2.choose_spec.trans h.symm).ge)

theorem struct_eq_eqGt : Struct18 (M := eqGtEq6 R T) (fn115 r) where
  mono {_ _ A B} h := FintypeImpMatrix2.le220 r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  fintypeMatrixSub2 t A := by
    obtain ⟨w, hw⟩ := A.2
    have h6 : FintypeImpMatrix2.val (univEqGt2 R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ LatticeSystem.Sub.pullback t ⊥).1 := by
      rw [LatticeSystem.Sub.one_eq_one3, LatticeSystem.Sub.pullback_one_eq_one, LatticeSystem.Sub.bot_sub_one_eq, ← hw]
      exact (univEq_bot_submodule_imp w.a w.k w.p t).symm
    have h8 : FintypeImpMatrix2.val (univEqGt2 R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [LatticeSystem.Sub.map_one_eq_one, ← hw]
      exact (univEq_map_actOn_eq w.a w.k w.p t).symm
    rw [eq477 r A w hw, eq477 r _ _ h6, eq477 r _ _ h8]
    simp only [FintypeImpMatrix2.fn115, r.fromRows_mul_eq_fromRows]
    ring

variable (R) in
def eqGt14 (t : T) : (eqGtEq6 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_eqGt_one_iff_mem_univEq {t : T} {x : Unit → GeneralPosition R T} : x ∈ (eqGt14 R t).1 ↔ x () ∈ univEqGt2 R t := by
  refine mem_univEq_iff_exists.trans ⟨?_, fun h => ⟨x, fun _ => h, actOn_zero_eq_zero _, actOn_one_matrix_eq2 _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [actOn_one_matrix_eq2]
  exact hy ()

theorem monotone_eqGt_imp : Monotone (eqGt14 R : T → _) := fun _ _ h _ hx => mem_eqGt_one_iff_mem_univEq.2 (monotone_univEq_imp_submodule h (mem_eqGt_one_iff_mem_univEq.1 hx))

theorem eqGt_top_eq_top : eqGt14 R (⊤ : T) = ⊤ := top_unique fun _ _ => mem_eqGt_one_iff_mem_univEq.2 (univEq_top_eq_top (R := R) (T := T) ▸ trivial)

theorem sup_eq_gt_along (a : ι → T) (t : Matrix κ ι R) :
    fn115 r (Finset.univ.sup fun i => LatticeSystem.Sub.along (fun k => t k i) (eqGt14 R (a i))) = r.N a t := by
  rw [eq477 r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [FintypeImpMatrix2.fn115, r.fromRows_zero_matrix_eq, r.zero, sub_zero]
  · rw [LatticeSystem.Sub.sup_one_eq_sup, Finset.sup_univ_eq_iSup]
    refine (univEq_zero_matrix_empty a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [LatticeSystem.Sub.mem_along_one_iff_exists_eq, mem_eqGt_one_iff_mem_univEq, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem dimOf_eq_iSup_eq {M : FinSystem.{0} R} (A : ι → M.Sub κ) :
    FinSystem.dimOf (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem FintypeImpMatrixImpZero.fintype_and_fintype : ∃ (M : FinSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FinSystem.dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun k => t k i) (U (a i))) = r.N a t := by
  have h := struct_eq_eqGt r
  obtain ⟨N, φ, hφ⟩ := (LatticeSystemRelFintypeSubImp.ofData (eqGtEq6 R T) _ h.fintypeSub_eq_gt).app3
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (eqGtEq6 R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (fn115 r A) := by
    intro ι _ A
    rw [← φ.appBotEqBot, hφ]
    simp only [inf_bot_eq, h.bot_bot, sub_zero]
  have hfin : N.rel (⊤ : N.toLatticeSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top_eq_top, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (eqGt14 R t), fun _ _ e => φ.mono (monotone_eqGt_imp e), ?_, fun a t => ?_⟩
  · simp only [eqGt_top_eq_top, φ.app_top_eq_top]
  · rw [dimOf_eq_iSup_eq, ← sup_eq_gt_along, ← ENNReal.toReal_ofReal (r := fn115 r _) (h.bot_bot.ge.trans (h.mono bot_le)), ← hlen,
      φ.app_sup_eq_sup]
    simp only [φ.app_along_eq_app]

end CoreLib.NSFn
