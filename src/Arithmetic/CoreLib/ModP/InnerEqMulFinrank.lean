module

public import Arithmetic.CoreLib.ModP.ZeroLeInner

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {Q : Zero2 a}

def fn149 (Q : Zero2 a) (B : Struct14 p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (Struct71 Q B)

variable {B B' C : Struct14 p} {ξ : M.F} {d : Vec p}
theorem struct39 (Q : Zero2 a) (B : Struct14 p) [FiniteDimensional (ZMod p) B] : Struct71 Q B (fn149 Q B) :=
  Classical.epsilon_spec (struct14 Q B)

variable (hQ : Q.Pred62)
include hQ
theorem bot_eq_zero2 : fn149 Q ⊥ = 0 := (struct39 Q ⊥).eq301 hQ .bot
theorem eq505 [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : fn149 Q (fn215 d ⊔ B) = Q.F d ⊞₂ fn149 Q B :=
  (struct39 Q _).eq301 hQ ((struct39 Q B).step hd)
theorem eq472 (hd : d ≠ 0) : fn149 Q (fn215 d) = Q.F d := by
  simpa [bot_eq_zero2 hQ] using eq505 hQ (B := ⊥) (d := d) (by simpa using hd)
theorem unit_eq_map_one (g : GLfin p) (B : Struct14 p) [FiniteDimensional (ZMod p) B] :
    a.unit2 g (fn149 Q B) = fn149 Q (B.map g.1.toLinearMap) := ((struct39 Q B).map g).eq301 hQ (struct39 Q _)
theorem nrm_pow_eq_mul (B : Struct14 p) [FiniteDimensional (ZMod p) B] : nrm (fn149 Q B) ^ 2 = fn148 Q * finrank (ZMod p) B :=
  (struct39 Q B).nrm_pow_eq hQ
theorem inner__sub_mul_finrank [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ inner_ ξ (Q.F u)) :
    inner_ ξ (fn149 Q C) - t * finrank (ZMod p) C ≤ inner_ ξ (fn149 Q B) - t * finrank (ZMod p) B := by
  refine aux147 (P := fun D => _ ≤ inner_ ξ (fn149 Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [eq505 hQ hd', finrank_zMod_eq_finrank hd']
  linarith [inner__add_inner__inner_ ξ (Q.F d) (fn149 Q D), ht d hd (ne_zero31 hd')]
theorem inner__eq_mul_finrank [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    inner_ (fn149 Q C) (fn149 Q B) = fn148 Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (struct39 Q B).le_inner_ hQ
  have up := inner__sub_mul_finrank hQ le lines
  rw [inner__eq_nrm_pow2, nrm_pow_eq_mul hQ] at up
  rw [inner__eq_inner_]
  exact le_antisymm (by linarith) ((struct39 Q C).mul_le11 fun u hu => lines u (le hu))
theorem mul_finrank_zMod_le [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    fn148 Q * finrank (ZMod p) C ≤ inner_ (fn149 Q B) (fn149 Q B') := by
  have up := inner__sub_mul_finrank hQ le' (t := 0) fun u _ hu => inner__eq_inner_ (Q.F u) _ ▸ (struct39 Q B).zero_le_inner_4 hu
  rw [inner__eq_inner_, inner__eq_mul_finrank hQ le] at up
  linarith
theorem pred_coordOf {n n' : M.F} (h : RFiltration.Opposite n n') (hk : ∀ i, RFiltration.Pred64 n n' (Q.F (e p i))) (s : Finset ℕ) :
    RFiltration.Pred64 n n' (fn149 Q (coordOf p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coordOf_empty_eq_bot, bot_eq_zero2 hQ]; exact h.pred_iff_struct.2 (struct_zero3 _ _)
  | insert i s hi ih =>
    rw [coordOf_insert_eq_coordOf, eq505 hQ (mt mem_coordOf_iff_mem.1 hi)]
    exact h.pred83 (hk i) ih

omit hQ in
theorem predDef_zero {G : VecImpCovec a} (h : Q.Def4 G) (i : ℕ) : G.PredDefEqv 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have one3 := (pred82 (a.hom (theoremAtSwapTheorem p 1 i)) (a.dimOf _ Unit)).2 h.2
  rw [← SysAction.unit2, ← SysAction.unit2, ← SysAction.unit2, G.gLfinNeZeroImpUnit _ _ (ne_zero12 0), G.gLfinImpUnit _ _ (isFinCovec_coordFn 0),
    Q.gLfinNeZeroImpUnit _ _ (ne_zero12 1)] at one3
  have form : aux49 (theoremAtSwapTheorem p 1 i) (coordFn p 0) = coordFn p 0 := by rw [theoremAtSwapTheorem, aux_theoremAt_eq_coordFn, fix]
  rw [aux49] at form
  rwa [form, theoremAtSwapTheorem, theoremAt_eq_one_eq, theoremAt_eq_one_eq, fix, Equiv.swap_apply_left] at one3

end CoreLib.ModP.Top
