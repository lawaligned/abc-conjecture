module

public import Arithmetic.CoreLib.ModP.Box
public import Arithmetic.CoreLib.ModP.FinrankZModEqFinrankZModKerAdd

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.Top
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]
theorem eq292 {x y : X} (hx : nrm x ^ 2 ≤ inner_ x y) (hy : nrm y ^ 2 ≤ inner_ x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_pow_eq_pow_add]
  linarith
variable [Convexity X]
theorem inner__eq_nrm_pow_add_inner_ (x y : X) : inner_ x (x ⊞₂ y) = nrm x ^ 2 + inner_ x y := by
  rw [inner_, nrm_pow_eq_nrm_pow_add_nrm, dist_eq_nrm2]; ring
theorem eq375 {x y z : X} (hx : inner_ x (y ⊞₂ z) ≤ inner_ x y + inner_ x z) (hy : inner_ y (x ⊞₂ z) ≤ inner_ y x + inner_ y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, inner_ w x + inner_ w y + inner_ w z ≤ inner_ (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [inner__add_inner__inner_ w x (y ⊞₂ z), inner__add_inner__inner_ w y z, inner__eq_inner_ w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [inner__eq_nrm_pow2] at h₁ h₂ h₃
  have h₄ := inner__add_inner__inner_ (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := inner__add_inner__inner_ (x ⊞₂ (y ⊞₂ z)) x z
  refine eq292 ?_ ?_ <;> rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm] <;> linarith [inner__eq_inner_ y x, inner__eq_inner_ z x, inner__eq_inner_ z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} (Q : Zero2 a)

def fn148 : ℝ := nrm (Q.F (e p 0)) ^ 2
theorem nrm_eq2 {d : Vec p} (hd : d ≠ 0) : nrm (Q.F d) ^ 2 = fn148 Q := by
  obtain ⟨g, hg, -⟩ := zero_eq7 (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.gLfinNeZeroImpUnit g _ (ne_zero12 0), SysAction.unit2, nrm_eq_nrm16, fn148]
theorem zero_le_inner_ {u v : Vec p} (hu : u ≠ 0) (fn94 : v ≠ 0) : 0 ≤ inner_ (Q.F u) (Q.F v) := by
  by_cases h : u ∈ fn215 v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.zModNeZeroImpSmul r v (left_ne_zero_of_smul hu), inner__eq_nrm_pow2]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := aux382 fn94 h
    rw [← Q.gLfinNeZeroImpUnit g _ (ne_zero12 0), ← Q.gLfinNeZeroImpUnit g _ (ne_zero12 1), SysAction.unit2, SysAction.unit2, inner__eq_inner_15, Q.inner_ZeroOneEqZero]
theorem flat {u v : Vec p} (fn94 : v ≠ 0) (hu : u ∉ fn215 v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := aux382 fn94 hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
  rw [← map_add, ← Q.gLfinNeZeroImpUnit g _ ne, ← Q.gLfinNeZeroImpUnit g _ (ne_zero12 0), ← Q.gLfinNeZeroImpUnit g _ (ne_zero12 1), SysAction.unit2, SysAction.unit2, SysAction.unit2,
    ← eq551, ← eq551, Q.zeroAddOneEqZero]

inductive Struct71 : Struct14 p → M.F → Prop
  | bot : Struct71 ⊥ 0
  | step {B x d} : Struct71 B x → d ∉ B → Struct71 (fn215 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : Struct14 p} {x y ξ : M.F} {d : Vec p}
theorem ne_zero31 (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem struct14 (Q : Zero2 a) (B : Struct14 p) [FiniteDimensional (ZMod p) B] : ∃ x, Struct71 Q B x :=
  aux147 (P := fun B => ∃ x, Struct71 Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace Struct71
theorem fin (h : Struct71 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : Struct71 Q B x) (g : GLfin p) : Struct71 Q (B.map g.1.toLinearMap) (a.unit2 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, SysAction.unit2, zero_eq_zero29]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, SysAction.unit2, eq551]
    change Struct71 Q _ (a.unit2 g _ ⊞₂ a.unit2 g _)
    rw [Q.gLfinNeZeroImpUnit g _ (ne_zero31 hd)]
    exact ih.step (by simpa using hd)
theorem eq407 (h : Struct71 Q B x) {g : GLfin p} (hg : ∀ v ∈ B, g.1 v = v) : a.unit2 g x = x := by
  induction h with
  | bot => exact zero_eq_zero29 _ _
  | step _ hd ih =>
    rw [SysAction.unit2, eq551]
    change a.unit2 g _ ⊞₂ a.unit2 g _ = _
    rw [Q.gLfinNeZeroImpUnit g _ (ne_zero31 hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v fn94 => hg v (mem_sup_right fn94)]
theorem mul_le11 (h : Struct71 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ inner_ ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ inner_ ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_zMod_eq_finrank hd]
    linarith [inner__add_inner__inner_ ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (ne_zero31 hd)]
theorem zero_le_inner_4 (h : Struct71 Q B x) (hd : d ≠ 0) : 0 ≤ inner_ (Q.F d) x := by
  simpa using h.mul_le11 fun u _ hu => zero_le_inner_ Q hd hu

variable (hQ : Q.Pred62)
include hQ
theorem neImpImp (h : Struct71 Q B x) (hd : d ∉ B) : inner_ (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.zero_le_inner_4 (ne_zero31 hd))
  obtain ⟨g, rfl, field35⟩ := zero_eq7 hd
  have := hQ _ (field35.mono fun n hn => (h.map g⁻¹).eq407 hn)
  rwa [← inner__eq_inner_15 (a.hom g) (a.dimOf g Unit), ← SysAction.unit2, ← SysAction.unit2, ← SysAction.unit_mul_eq_unit, mul_inv_cancel, SysAction.unit_one_eq,
    Q.gLfinNeZeroImpUnit g _ (ne_zero12 0)] at this
theorem nrm_pow_eq (h : Struct71 Q B x) : nrm x ^ 2 = fn148 Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [nrm_pow_eq_nrm_pow_add_nrm, finrank_zMod_eq_finrank hd, ih, h.neImpImp hQ hd, nrm_eq2 Q (ne_zero31 hd)]
    ring
theorem swap {u v : Vec p} (h : Struct71 Q C x) (hu : u ∉ C) (fn94 : v ∉ fn215 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => fn94 (mem_sup_right h)
  have u0 := ne_zero31 hu
  have v0 := ne_zero31 fn94
  refine eq375 ?_ ?_
  · rw [(h.step hu).neImpImp hQ fn94]
    exact add_nonneg (zero_le_inner_ Q v0 u0) (h.zero_le_inner_4 v0)
  · rw [(h.step hv').neImpImp hQ (not_mem hu fn94)]
    exact add_nonneg (zero_le_inner_ Q u0 v0) (h.zero_le_inner_4 u0)
private theorem eq445 (h : Struct71 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → fn148 Q ≤ inner_ x (Q.F u)) (h' : Struct71 Q B y) :
    x = y := eq292 (h.nrm_pow_eq hQ ▸ h'.mul_le11 lines) (h'.nrm_pow_eq hQ ▸ h'.mul_le11 lines)
theorem le_inner_ (h : Struct71 Q B x) : ∀ d ∈ B, d ≠ 0 → fn148 Q ≤ inner_ x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, fn94⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_zMod_eq_finrank fn94).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := ne_zero31 fn94
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [inner__eq_inner_]
  obtain rfl | h6 := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [inner__add_inner__inner_ (Q.F u) (Q.F v) x, zero_le_inner_ Q d0 v0, lines u hu d0, inner__eq_inner_ x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.zModNeZeroImpSmul r v h6, inner__eq_nrm_pow_add_inner_, nrm_eq2 Q v0, h.neImpImp hQ fn94, add_zero]
  by_cases hB : B ≤ fn215 u
  · obtain rfl : B = fn215 u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.eq445 hQ lines (Struct71.bot.step (by simpa using u0)), zero_eq, ← Q.zModNeZeroImpSmul r v h6,
      ← flat Q u0 (by simpa [smul_mem_iff _ h6] using fn94), inner__eq_nrm_pow_add_inner_, nrm_eq2 Q d0]
    exact le_add_of_nonneg_right (zero_le_inner_ Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, h8, x2⟩ := eq88 hwu
    have split := ker_eq hw (h8 ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := struct14 Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [h8] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => fn94 h.1
    have dim' : finrank (ZMod p) ↥(fn215 v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(fn215 v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_zMod_eq_finrank hv', finrank_zMod_eq_finrank_zMod_ker_add hw (h8 ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, x2 u (mem_span_singleton_self u)⟩)) d0
    rw [h.eq445 hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ fn94)]
    linarith [inner__add_inner__inner_ (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), zero_le_inner_ Q d0 (ne_zero31 hw'),
      inner__eq_inner_ (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem eq301 (h : Struct71 Q B x) (h' : Struct71 Q B y) : x = y := h.eq445 hQ (h.le_inner_ hQ) h'
end Struct71

end CoreLib.ModP.Top
