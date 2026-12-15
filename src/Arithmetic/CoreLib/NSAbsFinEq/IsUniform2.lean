module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoComapEqFilter
public import Arithmetic.CoreLib.NSAbsFinEq.EqGtIffPrimesEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

namespace UltrafilterFilterLeAtTopImp
open NSPred7
variable {R : UltrafilterFilterLeAtTopImp} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem pred_eq_gt_add_eq_gt_and {Z : impOmegaImp} {z} {V : τ → impOmegaImp} (h : R.Pred45 Z z) (l : ∀ β i, Loc (V β i)) (hi : R.EqFilterEqGt Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.Pred2 (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.Pred45 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.EqFilterEqGt (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨x2, hz, -⟩ := pred_iff_loc_and_and.1 h
  have x3 := fun i => ModP.Loc.piProd fun β => l β i
  refine Pred58.pred_and_eqFilter ?_ (fun i => ((x2 i).paired (x3 i)).comp fun c => c.1 + f i c.2) l hz
  refine eq170 (IsBigO.add (pred49 h hi) (IsBigO.add (eqFilter_eq_gt_div (2 * |C|)) hb)) (fun _ => zero_le_iSup3 _ _) ?_
  filter_upwards [zero_lt7] with i tendstoAtTop
  refine (iSup_map_eq_gt_add_prod_map (x2 i) (x3 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos tendstoAtTop, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem locAnd_update_eq_gt [DecidableEq σ] {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ} (h : R.LocAndFilterLe Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.Pred2 (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.LocAndFilterLe (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.EqGt Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := pred_eq_gt_add_eq_gt_and (h.pred16 α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.eqFilter_comp α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.LocAndFilterLe (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.eqGt34 h₃⟩
theorem pred_smul_add_and {Z₁ Z₀ : impOmegaImp} {z} {V : τ → impOmegaImp} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.FilterLeAnd z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((fn34 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (eqGt12.map fun ω β => V β i ω))) :
    R.Pred45 (fn274 u • Z₁ + Z₀) z ∧ R.EqFilterEqGt (fn274 u • Z₁ + Z₀) V := by
  refine Pred58.pred_and_eqFilter ?_ (fun i => ((l₁ i).paired (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine eq170 (IsBigO.add h (eqFilter_eq_gt_mul (hu.mono fun _ h => h.2))) (fun _ => zero_le_iSup3 _ _) ?_
  filter_upwards [hu] with i hu
  have := isProbabilityMeasure_subLog (z i) hu.1
  exact (iSup_map_eq_gt_prod_map_le ((l₁ i).paired (l₀ i)) (ModP.Loc.piProd fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (iSup_subLog_map_eq _ hu.1))
theorem LocAndFilterLe.eq39 {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) : R.ImpOneLe Z fun α => R.fn65 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.EqFilterEq fun i => iSupSetAbs ((fn34 (z α i)).map fun x => x % (Q α i : ℤ)) (uniformOnIcoZero (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, map_eq_gt_mod, iSup_eq_zero2]
      exact isBigO_zero _ _
    · exact eq170 (eqFilter_eq_gt_mul (mul_le_exp (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => zero_le_iSup3 _ _)
        (Eventually.of_forall fun i => iSup_map_eq_gt_mod_uniformOn_le _ (h1 α i))
  refine eq170 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => zero_le_iSup3 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (iSup_map_eq_gt2 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((iSup_eq_gt_map _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem ImpOneLe.comp {Z : σ → impOmegaImp} {t} (h : R.ImpOneLe Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.ImpOneLe (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have h8 : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have h9 : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h10 : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases h9 α with ⟨β, rfl⟩ | hα
    · rw [h8]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h10 (fun α => ?_) fun α => ?_
  · refine eq170 h' (fun _ => zero_le_iSup3 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => isProbabilityMeasure_uniformOn2 (u := Q' α i) (by exact_mod_cast h10 α i)
    have hle := iSup_map_eq_gt_map_le_iSup ((ModP.Loc.piProd fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => uniformOnIcoZero (Q' α i))
    rw [map_eq_gt_eq_gt] at hle
    simpa only [Function.comp_def, h8] using hle
  · rcases h9 α with ⟨β, rfl⟩ | hα
    · rw [h8]
      exact hE β
    · rw [hα]
      exact exists_eq_gt 1
  · rcases h9 α with ⟨β, rfl⟩ | hα
    · rw [h8]
      exact hQ β
    · exact Or.inl hα
theorem locAnd_and_locAnd_and {X Y X₂ Y₂ : impOmegaImp} {x y} (h : R.LocAndFilterLe ![X, Y] ![x, y]) (h₂ : R.LocAndFilterLe ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.Struct Q X X₂) :
    ∃ X₃, R.LocAndFilterLe ![X₃, Y] ![x, y] ∧ R.LocAndFilterLe ![X₃, Y₂] ![x, y] ∧ R.Struct Q X X₃ ∧ R.Struct Q X₃ X₂ := by
  have field84 : ∀ i, Loc (X i) := h.1 0
  have field67 : ∀ i, Loc (Y i) := h.1 1
  have h8 : ∀ i, Loc (X₂ i) := h₂.1 0
  have h9 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.FilterLeAnd x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := aux55 l hx
  have x2 := (pred_iff_loc_and_and.1 hW).1
  have key : ∀ {A B : impOmegaImp}, R.LocAndFilterLe ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) eqGt12) →
      R.LocAndFilterLe ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : Pred58 R A x fun _ : Unit => B := pred49 (hAB.pred16 0) (hAB.eqFilter_comp 0 (fun _ => 1) (by simp))
    have hn := eqFilter_eq_gt_mul (hQ.mono fun _ h => h.2)
    have h₃ := pred_smul_add_and (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (x2 i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (eq170 (((pred_iff_loc_and_and.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => zero_le_iSup3 _ _)
        (hQ.mono fun i hQ => iSup_map_eq_gt3 (x2 i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact locAnd4 h₃.1 (hAB.pred16 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have h10 : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, h9]
  refine ⟨_, c₁, c₂.aux445 l₃ (eqGt37 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine eq170 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact EqFilterEqGtRealAbs.aux37 _
  · simp only [Struct, h10, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact eq170 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((h10 i ω).symm.trans hc))

section Sec21
variable [DecidableEq σ] [DecidableEq τ]
theorem isUniform6 {Z : σ → impOmegaImp} (l : ∀ α i, Loc (Z α i)) (h : R.EqGtISup Z) : ∃ E, R.IsUniformEqGtAnd Z E := by
  choose E hE x2 using fun p : ℕ × Nat.Primes =>
    zMod_isUniform_eq_gt_of_exists (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    eq170 (eqGt_iff_primes_eq.1 h) (fun _ => zero_le_prOf2 _) (Eventually.of_forall x2)⟩
theorem IsUniformEqGtAnd.eqGt35 {Z : σ → impOmegaImp} {E} (h : R.IsUniformEqGtAnd Z E) (l : ∀ α i, Loc (Z α i)) : R.EqGtISup Z :=
  eqGt_iff_primes_eq.2 (eq170 h.2 (fun _ => zero_le_iSup3 _ _) (h.1.mono fun p hp => iSup_map_eq_gt_mod_eq_gt (fun α => l α p.1) hp))
theorem IsUniformEqGtAnd.comp {Z : σ → impOmegaImp} {E} (h : R.IsUniformEqGtAnd Z E) (e : τ ↪ σ) : R.IsUniformEqGtAnd (Z ∘ e) fun p => E p ∘ e :=
  isUniform_eq_gt_eq h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem IsUniformEqGtAnd.smul {Z : σ → impOmegaImp} {E} (h : R.IsUniformEqGtAnd Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties) :
    R.IsUniformEqGtAnd (fun α => g • Z α) fun p α => permute (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.permute (g p.1), eq170 h.2 (fun _ => zero_le_prOf2 _) (h.1.mono fun p hp => ?_)⟩
  exact (ModP.prOf_permute_eq_prOf (g p.1) ((hp.1.paired (ModP.Loc.piProd fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem IsUniformEqGtAnd.isUniform5 {Z Z' : σ → impOmegaImp} {E} (h : R.IsUniformEqGtAnd Z E) (e : ∀ α, R.EqFilterEqGtRealAbs (Z α) (Z' α)) : R.IsUniformEqGtAnd Z' E := by
  refine ⟨h.1, eq170 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_comapEq_filter))
    (fun _ => zero_le_prOf2 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases eqGt5 : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [eqGt5]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, eqGt5⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem IsUniformEqGtAnd.eq_gt {Z : σ → impOmegaImp} {E} (h : R.IsUniformEqGtAnd Z E) {α γ : σ} (h6 : α ≠ γ) {β χ : impTheoremOmega} (hβ : R.Exists2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.IsUniformEqGtAnd (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := isUniform_eq_gt_eq h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => fn31 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((isUnit_one_zMod_pow hβ h0).mono fun p hp => surjective3 h6 hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [fn31, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [fn31]
  · simp [fn31, hδ]
end Sec21

theorem LocAndFilterLe.eqGt33 {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ} (h : R.LocAndFilterLe Z z) : R.EqGtISup Z := by
  have hn := (h.2.2.add (eqFilter_eq_gt_div (Fintype.card σ * 2))).comp_tendsto R.tendsto_comapEq_filter
  refine eqGt_iff_primes_eq.2 (eq170 hn (fun _ => zero_le_iSup3 _ _) ?_)
  filter_upwards [one_mul_pow_le, R.tendsto_comapEq_filter.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_comapEq_filter.eventually zero_lt7] with p hp hz tendstoAtTop
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (iSup_map_eq_gt2 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((iSup_eq_gt_map _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (iSup_map_eq_gt_mod_uniformOn_le _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) tendstoAtTop]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem EqGtISup.comp {Z : σ → impOmegaImp} (h : R.EqGtISup Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.EqGtISup (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := isUniform6 l h
  exact (hE.comp e).eqGt35 fun β => l (e β)
theorem EqGtISup.aux445 {Z Z' : σ → impOmegaImp} (h : R.EqGtISup Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.EqGt Z Z') : R.EqGtISup Z' := by
  refine eqGt_iff_primes_eq.2 (eq170 ((IsBigO.comp_tendsto hl.symm R.tendsto_comapEq_filter).add (eqGt_iff_primes_eq.1 h))
    (fun _ => zero_le_iSup3 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := iSup_map_eq_gt2 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (eqGt12.map fun ω α => Z α p.1 ω)
  rwa [map_eq_map_eq (ModP.Loc.piProd fun α => l α p.1)] at this
theorem EqGtISup.eq_gt [DecidableEq σ] {Z : σ → impOmegaImp} (h : R.EqGtISup Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (h6 : α ≠ γ) {β χ : impTheoremOmega} (hβ : R.Exists2 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.EqGtISup (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := isUniform6 l h
  refine (hE.eq_gt h6 hβ h0).eqGt35 fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).paired (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end UltrafilterFilterLeAtTopImp

end CoreLib.NSAbsFinEq
