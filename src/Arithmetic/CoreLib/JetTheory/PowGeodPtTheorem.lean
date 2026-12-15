module

public import Arithmetic.CoreLib.JetTheory.StructJetTheory
public import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
public import Arithmetic.CoreLib.JetTheory.AlgLeAndLe
public import Arithmetic.CoreLib.JetTheory.NonemptyWittPtGeodPt
public import Arithmetic.CoreLib.JetTheory.OneDefProdCongr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open TransferProp

private theorem map_allAtoms {α β : Type} {q : β → Prop} {f : α → β} {x : Term α} (h : x.AllAtoms fun a => q (f a)) :
    (x.map f).AllAtoms q := Term.AllAtoms.aux35 (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem map_isValid {V V' : Type} (f : V → V') {a : Constraint V} (h : a.IsValid) : (a.map f).IsValid := by
  cases a <;> exact h

private theorem field167 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {σ : ℝ}
  {E : bool n → ModP.Omega → ZMod (p ^ n)} (d : StructLtIsUniform ζ (σ ^ 2) (one11 (JetTheory.Jet.eqOneDef n)) (oneDefProdCongr E)) {P : Struct39}

private theorem eq_eq (ok : P.IsValid (one11 (JetTheory.Jet.eqOneDef n)) (σ ^ 2)) (h6 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : Struct19 d.geodPt P D), Nonempty (AlgFpbarDep p (dep := JetTheory.Jet.eqOneDef n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.nonempty_wittPt_geodPt hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (nonempty_struct d.geodPt ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.le24)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.eqMul ▸ hΔ)
  exact ⟨D, m, nonempty_algFpbar (dep := JetTheory.Jet.eqOneDef n) m.a.rep (fun I β => m.zero3 h6 I β) (by linarith [ok.mulLe2])⟩

variable (ok : P.IsValid (one11 (JetTheory.Jet.eqOneDef n)) (σ ^ 2)) (h6 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : Struct19 d.geodPt P D}
  (h : AlgFpbarDep p (dep := JetTheory.Jet.eqOneDef n) m.a.T D P.N)
abbrev TransferProp.powGeodPtTheorem : Struct47 (JetTheory.Jet.eqOneDef n) := ⟨p, W.M, σ ^ 2, d.geodPt, P, ok, D, m, h6, h⟩

private theorem paired (hn : 0 < n) {s : ZeroZero2} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : Constraint (WittPt (ZMod (p ^ n)))) (ha : a.IsValid) :
    (powGeodPtTheorem d ok h6 h).Pair ((s.S n a).eval (absEqStepMul ζ E σ)) (constraintSpace p (ModP.Fbar p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, eqOne_nonempty hn ha.1, aux63 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := and_le_and2 hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, aux57 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem listTerm_structJet_finrankSub : ListTermConstraint structJetTheory finrankSubEvalConstraintSpace := by
  intro n V 𝒲 η hn x2 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := of_existsZero_eq2 (Jet.eqOneDef n)
  set k : ℝ := (𝒲.map fun q => ((numAtoms q.1 : ℝ) + numAtoms q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((numAtoms q.1 : ℝ) + numAtoms q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have h8 : ∀ q ∈ 𝒲, ((numAtoms q.1 : ℝ) + numAtoms q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (Jet.VarT (Jet.eqOneDef n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h9 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h10 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, fn94, par⟩ := eq_mul_and_eq_of_exists_zero (one11 (Jet.eqOneDef n)) εpos h9
  obtain ⟨σ₁, x3⟩ := field167 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex isUniform hσ hp val x4
  obtain ⟨P, x5, h11, h14, h15, ok, fn269⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := x3 σ ((le_max_right _ _).trans hσ)
  have h16 : P.Δ = ε * P.N := h15 ▸ ok.eqMul
  have h6 : P.R + P.Δ + 3 ≤ p := by
    rw [h14, h16, h11, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨zero5⟩ := Struct18.blocks ex (one11 (JetTheory.Jet.eqOneDef n)) (oneDefProdCongr E) (one_lt4 hn) (isUniform_eq_gt_oneDef isUniform)
  let d : StructLtIsUniform ζ (σ ^ 2) (one11 (JetTheory.Jet.eqOneDef n)) (oneDefProdCongr E) := ⟨ex, one_lt4 hn, isUniform_eq_gt_oneDef isUniform, zero5⟩
  obtain ⟨D, m, ⟨h⟩⟩ := eq_eq d ok h6 hp2
  let S := powGeodPtTheorem d ok h6 h
  have relAlgDef : x4 = S.X.relAlgDef S.P := congrArg₂ ModularVal.rel (aux56 d x5) (aux53 d x5 h11 h16)
  have pair := paired d ok h6 h hn (s := ⟨A, ε, hA, εpos⟩) x5 h11 h16
  refine ⟨?_, fun q hq => ?_⟩
  · have imp2 := (abs_le.1 S.abs_relAlg_sub_mul).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h15]; nlinarith
    have pos : 0 ≤ P.r * volume.real (absZeroZeroSection (JetTheory.Jet.VarT (JetTheory.Jet.eqOneDef n)) P.N) := fn94.le.trans fn269
    rw [relAlgDef]
    change -(10 * b * P.ε * (P.r * volume.real (absZeroZeroSection _ P.N))) ≤ S.X.relAlgDef S.P - P.r * volume.real (absZeroZeroSection _ P.N) at imp2
    nlinarith
  · have key := H S (h15.le.trans (min_le_left _ _)) _ (fun a => (ZeroZero2.S ⟨A, ε, hA, εpos⟩ n a).eval (absEqStepMul ζ E σ))
      (constraintSpace p (ModP.Fbar p) n P.N) (q.1.map (Constraint.map y)) (q.2.map (Constraint.map y))
      (map_allAtoms ((x2 q hq).1.mono fun a ha => pair _ (map_isValid y ha)))
      (map_allAtoms ((x2 q hq).2.mono fun a ha => pair _ (map_isValid y ha)))
    have h17 : ZeroZero2.N ⟨A, ε, hA, εpos⟩ * σ = P.N := h11.symm
    simp only [val, Term.aux_eval_eq_eval]
    rw [h17, relAlgDef]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.zero_lt_relAlg.le)
    rw [numAtoms_map_eq_numAtoms, numAtoms_map_eq_numAtoms]
    change C * _ * P.ε ≤ η
    rw [h15]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h8 q hq) hC) εpos.le).trans h10

end CoreLib.JetTheory
