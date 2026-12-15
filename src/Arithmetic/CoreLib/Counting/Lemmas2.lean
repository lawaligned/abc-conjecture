module

public import Arithmetic.CoreLib.Counting.ExistsFintypeBoolCube

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open W (F)
noncomputable section

def finImpSignType.aux36 [V : Val] (f : finImpSignType) (φ : fn294 → F → F) : finImpSignType :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma finImpSignType.eq241 [V : Val] (f : finImpSignType) (φ : fn294 → F → F) (v : fn294 → F) :
    (f.aux36 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma finImpSignType.aux345 {V V' : Val} (h : V.Le V') (f : @finImpSignType V) :
    ∃ (f' : @finImpSignType V') (r : @fn294 V' → @fn294 V), ∀ v, @finImpSignType.ev V' f' (fun t => v (r t)) = @finImpSignType.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, x2, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [finImpSignType.ev, Sum.elim_inl, Sum.elim_inr, x2, hφ, e.injective.extend_apply]

lemma Val.aux512 (V : Val) : Val.fn283.Le V := fun t => t.elim

end
end CoreLib.Counting
