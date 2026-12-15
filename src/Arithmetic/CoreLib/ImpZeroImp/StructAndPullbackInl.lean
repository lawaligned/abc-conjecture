module

public import Arithmetic.CoreLib.ZeroLtImpExistsMem.SumBoxProd
import Arithmetic.CoreLib.NSImpImp.OfExistsFinFintype

@[expose] public section

open Finset Filter Topology

namespace CoreLib

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : ImpZeroImp P} {O : MemSetImp} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem ImpZeroImp.Struct19.struct_and_pullback_inl_eq_and_struct (hF : F.Struct19 O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.Struct19 O ∧ G.pullback Sum.inl = F ∧
      ∀ x : Struct33 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullback (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact NSImpImp.ImpImp5.pullback_inl_eq_and_le ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem ImpZeroImp.struct_and_pullback_inl {P Z Ω : Type} [Fintype Ω] (F : ImpZeroImp P) (O : MemSetImp) (hF : F.Struct19 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.Struct19 O ∧ G.pullback Sum.inl = F ∧
      ∀ x : Struct33 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullback (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (NSComapImpZero.struct_imp_struct_and F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : NSComapImpZero.ComapImpZeroImp w fun G => G.Struct19 O :=
    ⟨fun f h => ImpZeroImp.Struct19.pullback h f, fun F σ h => ImpZeroImp.Struct19.struct_and_pullback_inl_eq_and_struct h hw hw1 σ⟩
  exact (fin.aux339 F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end CoreLib
