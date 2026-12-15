module

public import Arithmetic.CoreLib.Networks.Lemmas10
public import Arithmetic.CoreLib.Networks.ZeroLtOneOneTrivObj
public import Arithmetic.CoreLib.Networks.NonemptyMulFintype
public import Arithmetic.CoreLib.Networks.DimOfEqDimOfMul
public import Arithmetic.CoreLib.Networks.TendstoEqGtCard
public import Arithmetic.CoreLib.Networks.NonemptyZeroImp3

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

theorem nonempty_finSystem (F : Flat) (hF : F.Pred35) : Nonempty (FinSystemZeroMassTotalOfEq F) := by
  obtain ⟨r, hr, hs⟩ := finsetBit_and_struct F
  have h0 : MoveFintypeImp r := ⟨hs, hr.move, hr.eq26, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_zeroImp5
  obtain ⟨m⟩ := h0.nonempty_zeroTriv ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (MulFintypeImp r I I') := fun _ _ hd => nonempty_mulFintype hF hr h0 hd
  refine ⟨⟨m.W.N, h0.totalOf m, m.F, h0.dimOf_iSup_eq_gt_move_step_eq m, h0.eq_eq6 m, h0.add' m, finsetDisjoint h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E fn94
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have tendstoAtTop := tendsto_eq_gt_card h0 m w.A s ⟨fun i => ⟨(fn94.1 i).1, (fn94.1 i).2.1⟩, fn94.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => cardMulSSup (eqGtG_nonneg F.toImpZeroImp (absInlFalse6 E j L)) s I j L) hyperfilterDefFinsetBit
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (eqGtTrivObj r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [cardMulSSup]
    · have := ((hr.eq21 hF s I E fn94 (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold cardMulSSup; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), cardMulSSup (eqGtG_nonneg F.toImpZeroImp (absInlFalse6 E j L)) s I j L ∈ U := by
    filter_upwards [inner, tendstoAtTop (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end CoreLib.Networks
