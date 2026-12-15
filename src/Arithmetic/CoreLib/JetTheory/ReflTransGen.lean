module
public import Arithmetic.CoreLib.JetTheory.AtTop
import Arithmetic.CoreLib.JetTheory.WithinAndZeroLt

@[expose] public section
noncomputable section
namespace CoreLib.JetTheory
open ModP
variable {p m : ℕ} [Fact p.Prime] {N N₀ : Struct50 p m}

private theorem reflTransGen2 (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (VecPow p m)).Finite := iff_finite.1 hN
  refine NSEqAndEq.reflTransGen (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem low_eq_one_fin_eq_gt_add (d : ℕ) : low p m d = fn264 (1 : fn85 p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, NSEqAndEq.gen (1 : fn85 p m) (fun _ => m + 1) l = basisVec l := fun l => by
    rw [NSEqAndEq.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (NSEqAndEq.le_iff_gen_mem.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (NSEqAndEq.gen_mem 1 _ ⟨l, hl⟩)

theorem of_exists8 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : fn85 p m) (j : Fin d → ℕ),
    carrierEqAbsAtTopSingle.Within g d ∧ carrierEqAbsAtTopSingle.Within g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = fn264 g j := by
  have chain := reflTransGen2 (low2 d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, NSExistsSetZero.aux437 d, NSExistsSetZero.within_inv (NSExistsSetZero.aux437 d), fun _ => le_rfl, low_eq_one_fin_eq_gt_add d⟩
  | head moveOneOffPart _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := NSEqAndEq.within_and_zero_lt hj moveOneOffPart
    refine ⟨g * g', _, NSExistsSetZero.within_mul hg hg', NSExistsSetZero.within_inv (NSExistsSetZero.within_mul hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem OrAtTopDef.aux238 (h : OrAtTopDef N) : ∃ g, Struct42 g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := iff_exists_le_low.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := of_exists8 hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := of_exists8 (N := N ⊓ low p m d) inf_le_right
    have statement_eq : field35 g d = field35 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [statement_eq, ← eq]; exact eq_low_field_one hd)⟩

theorem aux239 (hN : N.FG) (le : N₀ ≤ N) {P : Struct50 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : fn85 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ fn264 g j →
      P (fn264 g j) → P (fn264 g (Function.update j l (j l + 1)))) : P N := by
  have chain := reflTransGen2 hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain moveOneOffPart ih =>
    have below := ih (aux372 hN moveOneOffPart.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := iff_exists_le_low.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := of_exists8 hd
    obtain ⟨g', l, -, pos, statement_eq, rfl⟩ := NSEqAndEq.within_and_zero_lt hj moveOneOffPart
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← statement_eq] at up

end CoreLib.JetTheory
