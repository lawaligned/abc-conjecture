module

public import Arithmetic.CoreLib.ProjLine.TheoremSubUnit
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ProjLine
variable {K : Type} [Field K] {M N P : FinSystem.{0} K}

theorem boxProd_unit_eq_gt_eq (A : M.Sub Unit) : (boxProd fun _ : Unit => A) = A :=
  LatticeSystem.Sub.ext fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem actOn_comp_compLeft_eq_compLeft_comp_actOn {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    actOn W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ actOn W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul, map_sum]

def AppFintypeSub.appEqGt (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    AppFintypeSub M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  appEqApp2 A B := Subtype.ext (Submodule.map_sup _ _ _)
  fintypeMatrix2 t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, actOn_comp_compLeft_eq_compLeft_comp_actOn]
  subLe {ι} _ A B h := by
    rw [← FinSystem.rel_toReal_eq_dimOf h, ← FinSystem.rel_toReal_eq_dimOf (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (FinSystem.rel_ne6 _ _) (rel ι A B h)
  appBotEqBot ι _ := Subtype.ext (Submodule.map_bot _)

section ImpImp2
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem carrierEq_le_carrierEq_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    LatticeSystem.carrierEqAbsExists A B S ≤ LatticeSystem.carrierEqAbsExists A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ LatticeSystem.carrierEqAbsExists A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem mem_carrierEq_bot_iff_eq_mem {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ LatticeSystem.carrierEqAbsExists A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def oneEqOneZeroOmit (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem eq_gt_actOn_oneEq_eq_actOn_eq {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => actOn M.W (oneEqOneZeroOmit ι t) x (i, k)) = actOn M.W t fun k => x (i, k) := by
  funext k
  rw [actOn_eq_sum_smul, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [oneEqOneZeroOmit, hj]) (by simp)]
  simp [actOn_eq_sum_smul, oneEqOneZeroOmit]

theorem mem_carrierEq_app_one {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : AppFintypeSub (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA (FinSystem.rel_ne6 _ _)) (M.toLatticeSystemStrictFintypeSubRel.fn148 P Q hQP (FinSystem.rel_ne6 _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ LatticeSystem.carrierEqAbsExists P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ LatticeSystem.carrierEqAbsExists A B T.1, ((fun k => x ((), k)) - actOn M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((actOn M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      LatticeSystem.carrierEqAbsExists P Q (T.map (f.compLeft ι)) = (LatticeSystem.carrierEqAbsExists A B T).map (actOn M.W (oneEqOneZeroOmit ι t)) ⊔ LatticeSystem.carrierEqAbsExists P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (carrierEq_le_carrierEq_iff.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - actOn M.W (oneEqOneZeroOmit ι t) fun p => (y p.1).1 p.2, (mem_carrierEq_bot_iff_eq_mem hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := eq_gt_actOn_oneEq_eq_actOn_eq t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => actOn M.W (oneEqOneZeroOmit ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => eq_gt_actOn_oneEq_eq_actOn_eq t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (eq_gt_actOn_oneEq_eq_actOn_eq t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA (FinSystem.rel_ne6 _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.toLatticeSystemStrictFintypeSubRel.fn148 P Q hQP (FinSystem.rel_ne6 _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (oneEqOneZeroOmit ι t) T.2) ((LatticeSystem.fn148 P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨AppFintypeSub.appEqGt f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨LatticeSystem.carrierEqAbsExists P Q ⊥, (LatticeSystem.fn148 P Q hQP).bot_mem ι⟩
    have := (M.rel_le_rel4 _ _ O).trans (M.rel_le_rel6 (oneEqOneZeroOmit ι t) ⟨LatticeSystem.carrierEqAbsExists A B T.1, T.2⟩ ⟨LatticeSystem.carrierEqAbsExists A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← eq_gt_actOn_oneEq_eq_actOn_eq]
      convert (mem_carrierEq_bot_iff_eq_mem hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - actOn M.W (oneEqOneZeroOmit Unit t) y,
        (mem_carrierEq_bot_iff_eq_mem hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← eq_gt_actOn_oneEq_eq_actOn_eq] at hx
      exact hx
end ImpImp2

end CoreLib.ProjLine
