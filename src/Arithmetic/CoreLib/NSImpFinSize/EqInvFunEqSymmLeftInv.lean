module

public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

noncomputable section
namespace CoreLib.NSImpFinSize2
open NeZeroImp
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (Sample N)}

abbrev ImpFinSizeDefFinset (I : Finset N) : Type := (n : I) → Fin (Alphabet.size (n : N))

def fn40 (I : Finset N) (ω : Sample N) : ImpFinSizeDefFinset I := fun n => ω n

def memTheoremSample (I : Finset N) (ω : Sample N) (a : ImpFinSizeDefFinset I) : Sample N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem ofCoords_iff_eq {ω ω' : Sample N} : ofCoords I ω ω' ↔ fn40 I ω = fn40 I ω' := Iff.rfl

theorem memTheorem_eq7 (ω : Sample N) (a : ImpFinSizeDefFinset I) : fn40 I (memTheoremSample I ω a) = a :=
  funext fun n => by simp [fn40, memTheoremSample]

theorem offPart_memTheorem (ω : Sample N) (a : ImpFinSizeDefFinset I) : offPart I (memTheoremSample I ω a) ω :=
  offPart_iff_not_mem_eq.2 fun n hn => by simp [memTheoremSample, hn]

theorem extend2_eq2 (a : ImpFinSizeDefFinset I) : fn40 I (extend2 I a) = a :=
  funext fun n => by simp [fn40, extend2]

theorem offPart_extend2 (a b : ImpFinSizeDefFinset I) : offPart I (extend2 I a) (extend2 I b) :=
  offPart_iff_not_mem_eq.2 fun n hn => by simp [extend2, hn]

theorem ofCoords_extend2 (ω : Sample N) : ofCoords I (extend2 I (fn40 I ω)) ω :=
  ofCoords_iff_eq.2 (extend2_eq2 _)

theorem eq366 {ω ω' : Sample N} (h : ofCoords I ω ω') (h' : offPart I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [ofCoords_iff_mem_eq.1 h n hn, offPart_iff_not_mem_eq.1 h' n hn]

theorem offPart_le_ofCoords (hd : Disjoint I I') : offPart I ≤ ofCoords I' :=
  fun _ _ e => ofCoords_iff_mem_eq.2 fun n hn => offPart_iff_not_mem_eq.1 e n (Finset.disjoint_right.1 hd hn)

def extend2TheoremRenaming (I : Finset N) (g : Equiv.Perm (Sample N)) (a : ImpFinSizeDefFinset I) : ImpFinSizeDefFinset I :=
  fn40 I (g (extend2 I a))

theorem eq_extendTheorem (hg : Renaming g I) (ω : Sample N) : fn40 I (g ω) = extend2TheoremRenaming I g (fn40 I ω) :=
  (hg.2 _ _ (ofCoords_extend2 ω)).symm

theorem injective_extendTheorem (hg : Renaming g I) : Function.Injective (extend2TheoremRenaming I g) := by
  intro a b e
  have hoff : offPart I (g (extend2 I a)) (g (extend2 I b)) :=
    (offPart I).trans (hg.1 _) ((offPart I).trans (offPart_extend2 a b) ((offPart I).symm (hg.1 _)))
  have := g.injective (eq366 (ofCoords_iff_eq.2 e) hoff)
  rw [← extend2_eq2 a, this, extend2_eq2]

theorem eq370 {g' : Equiv.Perm (Sample N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : extend2TheoremRenaming I g = extend2TheoremRenaming I g') : g = g' := by
  ext1 ω
  refine eq366 (ofCoords_iff_eq.2 ?_) ((offPart I).trans (hg.1 ω) ((offPart I).symm (hg'.1 ω)))
  rw [eq_extendTheorem hg, eq_extendTheorem hg', e]

theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => injective_extendTheorem hg ?_⟩
  · simpa using (offPart I).symm (hg.1 (g.symm ω))
  · change extend2TheoremRenaming I g (fn40 I _) = extend2TheoremRenaming I g (fn40 I _)
    rw [← eq_extendTheorem hg, ← eq_extendTheorem hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def ofBijectiveExtendTheoremBijective_of_finite (hg : Renaming g I) : Equiv.Perm (ImpFinSizeDefFinset I) :=
  Equiv.ofBijective (extend2TheoremRenaming I g) (injective_extendTheorem hg).bijective_of_finite

theorem ofCoords_extend2_ofBijective_extend2 (hg : Renaming g I) (a : ImpFinSizeDefFinset I) :
    ofCoords I (extend2 I (ofBijectiveExtendTheoremBijective_of_finite hg a)) (g (extend2 I a)) := ofCoords_extend2 _

theorem memTheorem_symm_memTheorem_eq (e : Equiv.Perm (ImpFinSizeDefFinset I)) (ω : Sample N) :
    memTheoremSample I (memTheoremSample I ω (e (fn40 I ω))) (e.symm (fn40 I (memTheoremSample I ω (e (fn40 I ω))))) = ω := by
  refine eq366 (I := I) (ofCoords_iff_eq.2 ?_) ((offPart I).trans (offPart_memTheorem _ _) (offPart_memTheorem _ _))
  rw [memTheorem_eq7, memTheorem_eq7, e.symm_apply_apply]

def eqInvFunEqSymmLeft_inv (I : Finset N) (e : Equiv.Perm (ImpFinSizeDefFinset I)) : Equiv.Perm (Sample N) where
  toFun ω := memTheoremSample I ω (e (fn40 I ω))
  invFun ω := memTheoremSample I ω (e.symm (fn40 I ω))
  left_inv := memTheorem_symm_memTheorem_eq e
  right_inv := memTheorem_symm_memTheorem_eq e.symm

theorem eqInv_eq (e : Equiv.Perm (ImpFinSizeDefFinset I)) (ω : Sample N) :
    fn40 I (eqInvFunEqSymmLeft_inv I e ω) = e (fn40 I ω) := memTheorem_eq7 _ _

theorem renaming_eqInv (e : Equiv.Perm (ImpFinSizeDefFinset I)) : Renaming (eqInvFunEqSymmLeft_inv I e) I := by
  refine ⟨fun ω => offPart_memTheorem _ _, fun ω ω' h => ofCoords_iff_eq.2 ?_⟩
  rw [eqInv_eq, eqInv_eq, ofCoords_iff_eq.1 h]

theorem iff2 {Y : VarT N} (hY : Y.Supported I) {a a' b b' : Sample N} (ha : ofCoords I a a') (hb : ofCoords I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem entropy_move_eq_entropy (hg : Renaming g I) {Y : VarT N} (hY : Y.Supported I) : entropy I (Y.move g) = entropy I Y := by
  classical
  have hg' := renaming_symm hg
  unfold entropy
  refine Fintype.expect_equiv (ofBijectiveExtendTheoremBijective_of_finite hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (ofBijectiveExtendTheoremBijective_of_finite hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (iff2 hY (ofCoords_extend2_ofBijective_extend2 hg' a) (ofCoords_extend2_ofBijective_extend2 hg' b)).symm

theorem eq96 {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end CoreLib.NSImpFinSize2
