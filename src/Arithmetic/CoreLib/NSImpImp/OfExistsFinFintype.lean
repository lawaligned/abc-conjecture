module

public import Arithmetic.CoreLib.NSImpImp.ExistsImpFintype

@[expose] public section

open Finset

namespace CoreLib.NSImpImp.ImpImp5
open NSComapImpZero NSAux31

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : ImpImp5 P Z Ω)

theorem of_exists_finFintype : ∃ ψ : FinFintypeImpAttributeFin ℚ (P ⊕ Z) → ℝ, Struct14 ψ ∧ (∀ W : FinFintypeImpAttributeFin ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : Struct33 P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (mulFinFintypeEq (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : FinFintypeImpAttributeFin ℚ (P ⊕ Z), ZeroLtImpExistsMem D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : FinFintypeImpAttributeFin ℚ (P ⊕ Z), CoreLib.ExistsImpEq U.f (1 * U).f := fun U =>
    CoreLib.ExistsImpEq.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : FinFintypeImpAttributeFin ℚ (P ⊕ Z), CoreLib.ExistsImpEq (1 * U).f U.f := fun U =>
    CoreLib.ExistsImpEq.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (monoImp (D := D)).fn287 one_eq_one6
    {r | (∃ W : FinFintypeImpAttributeFin ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : Struct33 P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, mulFinFintypeEq (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : FinFintypeImpAttributeFin ℚ (P ⊕ Z), ZeroLtImpExistsMem D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact le_mul16 (D.eq_exp_average_defSum hW ▸ Real.exp_pos _) fun r hr => (hr.eq52 (drop U)).existsImp_tensorProd_mul W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : CoreLib.ExistsImpEq (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          CoreLib.ExistsImpEq.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.zero_lt6 _)]
        exact le_mul16 (inv_pos.2 (D.zero_lt6 _)) fun r hr =>
          ((hr.eq52 (move.tensorProd (CoreLib.ExistsImpEq.aux37 U.f))).existsImp_inv_mul (push_ne_zero hx _)).eq52 (pad U)
      · exact le170 fun r hr => le189 (ExistsImpFintype.existsImp_tensorProd3 h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem pullback_inl_eq_and_le : ∃ G : ImpZeroImp (P ⊕ Z), G.Struct19 D.O ∧ G.pullback Sum.inl = D.F ∧ ∀ x, G.val x ≤ average D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, x2⟩ := D.of_exists_finFintype
  obtain ⟨G, hG⟩ := ImpZeroImp.eq_log_mulFin_push hψ
  have hpos : ∀ x : Struct33 (P ⊕ Z), x.T ≠ 0 → 0 < ψ (mulFinFintypeEq (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hx x.y)
    one_pos.trans_le (hψ.one_le15 _ t ht)
  have h6 : ∀ {Q : Type} (H : ImpZeroImp Q) (x : Struct33 Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (defSumLogStruct T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.rescaleBy _ D.zero_lt4.le).val x ≤ average D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (h6 _ x hx).trans_le (zero_le_average _ _ D.nonneg x)
    rw [ImpZeroImp.rescaleBy_eq_mul, hG, ← le_div_iff₀' D.zero_lt4, ← average_defSum_push_eq, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (push_ne_zero hx _)).trans_eq (D.eq_exp_average_defSum (push_ne_zero hx _))
  refine ⟨G.rescaleBy _ D.zero_lt4.le, ImpZeroImp.Struct19.rescaleBy (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    ImpZeroImp.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.average_defSum_inl_comp x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.impFintypeDecidableEqFintypeImp S y fun v => isEmptyElim v, G.impFintypeDecidableEqFintypeImp T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (defSumLogStruct S y) hS) (x2 _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (h6 _ x hx).trans_le (ImpZeroImp.zero_le29 _ x)
    show _ ≤ D.G * G.val (defSumLogStruct x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.zero_lt4, Real.le_log_iff_exp_le (hpos (defSumLogStruct x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end CoreLib.NSImpImp.ImpImp5
