module

public import Arithmetic.CoreLib.ModP.EqInvSmulBigSum
public import Arithmetic.CoreLib.ModP.DimOfEqGtOne
public import Arithmetic.CoreLib.ModP.ExistsVarPathCoordIdx

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSExistsVarPath
open MetricCone
variable {p : ℕ} [Fact p.Prime]

theorem zero_mem_and_coordFn {M M' : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)}
    (h6 : ZeroMemSmul 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, IsFinCovec p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : AdmissibleWt p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordFn p 0), B'.H γ (coordFn p 0)) ∈ 𝒦 :=
  have h := B.mem59 B' h6 1 0 (fun d hd => hF d fun e => hd (by simp [e, SupportSubsetRange])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (ne_zero12 0), h.2 _ (isFinCovec_coordFn 0) (by simp [LtSingleOne])⟩

theorem struct_imp_ge_zero {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : RFiltration.Struct48 (fun j : σ × {γ : ℝ → ℝ≥0 // AdmissibleWt p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (coordFn p (n j.1)) := by
  obtain ⟨𝒦, -, mem, pred5⟩ := B.aux379 (fun α => e p (n α)) (fun α => coordFn p (n α))
    (fun _ => isFinCovec_coordFn _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.opposite2 j.2.2 (isFinCovec_coordFn _) (by simp),
    fun i j => ⟨pred5 _ _ i.2.2 _ (mem _ _ j.2.2).1, pred5 _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem pred_of_exists (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, Pred24 t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem Pred24.injective2 {L : Type} {t : L → ℕ ↪ ℕ} (h : Pred24 t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : ModPSystem p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : Pred24 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : Pred24 t)
include hq hs ht

theorem eq_and_eq_sqrt : ∃ (M₀ : FinSystem.{0} (Fbar p)) (φ ψ : M₀.toLatticeSystem.Hom W.M.toLatticeSystem)
    (hφ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := W.M) (φ.app Unit S) = FinSystem.dimOf S)
    (hψ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := W.M) (ψ.app Unit S) = FinSystem.dimOf S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, ExistsVarPathCoordIdx i y) → ∃ x, FinSystem.fn101 φ hφ x = y (s α) ∧
      FinSystem.fn101 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • bigSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := dimOf_eq_app_eq_dimOf_eq_app (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, ExistsVarPathCoordIdx i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • bigSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, Struct9 i (s α) (t ⟨α, l⟩) := fun α l => (Struct9.nonempty6 ..).some
      refine dimOf_eq_gt_one (I := fun α => rangeImageEq p (s α) i) (fun _ _ ne => disjoint_rangeImage (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjoint_rangeImage (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.tame_rangeImage_and_eq (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem dimOf_eq_app_eq2 [DecidableEq σ] (D : ImpGeZeroImpOmega W) : ∃ (M₀ : FinSystem.{0} (Fbar p)) (φ ψ : M₀.toLatticeSystem.Hom W.M.toLatticeSystem)
    (hφ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := W.M) (φ.app Unit S) = FinSystem.dimOf S)
    (hψ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := W.M) (ψ.app Unit S) = FinSystem.dimOf S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // AdmissibleWt p γ} → M₀.F), RFiltration.Struct48 x x' ∧ ∀ α γ,
      FinSystem.fn101 φ hφ (x (α, γ)) = D.field118 γ.1 (coordOf p (s α 0)) ∧ FinSystem.fn101 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • bigSum Finset.univ fun l => D.field118 (γ.1 ∘ fn132 p √(q α)) (coordOf p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := eq_and_eq_sqrt (W := W) hq hs ht
  have link : ∀ γ, AdmissibleWt p γ → ∀ n, (D.B all).F γ (e p n) = D.field118 γ (coordOf p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (ne_zero12 n), e, linForm_single_one_eq]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // AdmissibleWt p γ}, ∃ x x', FinSystem.fn101 φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FinSystem.fn101 φ hφ x' = (D.B all).H j.2.1 (coordFn p (s j.1 0)) ∧ FinSystem.fn101 ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        bigSum Finset.univ fun l => D.field118 (j.2.1 ∘ fn132 p √(q j.1)) (coordOf p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := aux180 (D.B all) (s α)
    obtain ⟨B', hB'⟩ := eq_inv_smul_bigSum (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : AdmissibleWt p 1 := AdmissibleWt.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := zero_mem_and_coordFn B B' (zeroMem_eq φ ψ hφ hψ)
      (fun d hd => (h α _ (existsVar_eq_gt_all D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (existsVar_eq_gt_all_one D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (ne_zero12 0), lmapDomain_eq, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, coordFn_eq_coordFn, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [lmapDomain_eq, link _ (admissibleWt_comp hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' x2 using key
  have comm := struct_imp_ge_zero (D.B all) hs.injective2
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (opposite10 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), x2 _⟩⟩
  · rw [hx, hx']; exact comm.opposite2 j
  · rw [← pred82 φ hφ, ← pred82 φ hφ, hx, hx', hx, hx']; exact comm.pred5 i j

end CoreLib.ModP.NSExistsVarPath
