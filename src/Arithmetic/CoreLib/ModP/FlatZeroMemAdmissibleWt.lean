module

public import Arithmetic.CoreLib.ModP.LeTruncModEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev truncModAbbrevImp (i : ℕ) (E : σ → Omega → ZMod (p ^ n)) : Omega → σ → ZMod (p ^ i) := fun ω α => truncMod p i (E α ω)
abbrev pDigitOneStructure (i : ℕ) (E : σ → Omega → ZMod (p ^ n)) : Omega → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => pDigit p a.1.2 (E a.1.1 ω)

structure FlatZeroMemAdmissibleWt (D : ImpGeZeroImpOmega W) (E : σ → Omega → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : ZeroMemSmulGeZero 𝒦
  field118 : ∀ {γ}, AdmissibleWt p γ → ∀ α, ∀ i < n, D.field118 γ (pDigit p i ∘ E α) ∈ 𝒦
  inPolar : ∀ x ∈ 𝒦, InPolar x
  fix : ∀ x ∈ 𝒦, DependsOnRV (fun ω α => E α ω) x
  field39 : ∀ {Δ : Type} (Z : Omega → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → pDigit p i (E α ω) = pDigit p i (E α ω')) → ofRV W Z ∈ 𝒦

namespace FlatZeroMemAdmissibleWt
variable {D : ImpGeZeroImpOmega W} {E : σ → Omega → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : FlatZeroMemAdmissibleWt D E 𝒦)
include h
omit [Fintype σ] in
theorem truncMod (α : σ) {i : ℕ} (hi : i ≤ n) : ofRV W (truncMod p i ∘ E α) ∈ 𝒦 :=
  h.field39 _ (fun β k => β = α ∧ k < i) fun _ _ => (truncMod_eq_truncMod_iff_lt_pDigit_eq hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : ofRV W (truncModAbbrevImp i E) ∈ 𝒦 :=
  h.field39 _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (truncMod_eq_truncMod_iff_lt_pDigit_eq hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : ofRV W (pDigitOneStructure i E) ∈ 𝒦 :=
  h.field39 _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem fn165 (α : σ) : bigSumRangeEq2 W n (E α) ∈ 𝒦 := h.flat.bigSum_mem fun _ hi => h.truncMod α (Finset.mem_range.1 hi).le
theorem fn28 : bigSumUnivEq W n E ∈ 𝒦 := h.flat.bigSum_mem fun α _ => h.fn165 α
omit [Fintype σ] in
theorem fn244 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) (α : σ) : fn244 D n γ (E α) ∈ 𝒦 :=
  h.flat.bigSum_mem fun i hi => h.field118 (hγ i) α i (Finset.mem_range.1 hi)
end FlatZeroMemAdmissibleWt

variable [W.IsDense] [DecidableEq σ] {E L : σ → Omega → ZMod (p ^ n)}
theorem flatZero (D : ImpGeZeroImpOmega W) (hE : IsUniform fun ω α => E α ω) : ∃ 𝒦, FlatZeroMemAdmissibleWt D E 𝒦 := by
  classical
  have hd := isUniform_fin_eq_gt_pDigit_comp hE
  obtain ⟨𝒦, flat, field118, mem, -⟩ := D.flat (E := fun a : σ × Fin n => pDigit p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => field118 _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (pDigit p a.2) (congrFun e a.1), fun Z P eqGt5 => ?_⟩
  rw [ofRV_eq_bigSum_eq hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (eqGt5 ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.bigSum_mem fun a _ => ?_
  rw [← D.one _ ((isUniform_eq_gt_iff.1 hd).1 a)]
  exact field118 _ a (AdmissibleWt.const 1)

omit [W.IsDense] in
theorem isUniform_truncMod (hE : IsUniform fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : IsUniform (truncModAbbrevImp i E) := by
  have := hE.comp (cardDiv2 ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact truncMod_eq_castHom_pow_dvd_pow_zMod_pow hi _

theorem bigSum_eq_bigSum_range (hE : IsUniform fun ω α => E α ω) : bigSumUnivEq W n E = bigSum (Finset.range n) fun i => ofRV W (truncModAbbrevImp i E) := by
  obtain ⟨D⟩ := aux457 (W := W)
  obtain ⟨𝒦, h⟩ := flatZero D hE
  refine (h.flat.bigSum_eq_gt_bigSum_eq_gt_eq fun α _ i hi => h.truncMod α (Finset.mem_range.1 hi).le).trans (bigSum_eq_bigSum4 fun i hi => ?_)
  exact (ofRV_eq_bigSum_eq (e := fun α => truncMod p i ∘ E α) (isUniform_truncMod hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem LeTruncModEq.ofRV_truncMod_eq_ofRV (h : LeTruncModEq E L) {i : ℕ} (hi : i ≤ n) : ofRV W (truncModAbbrevImp i L) = ofRV W (truncModAbbrevImp i E) :=
  ofRV_eq_ofRV3 (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem LeTruncModEq.fn28 (h : LeTruncModEq E L) (hE : IsUniform fun ω α => E α ω) : bigSumUnivEq W n L = bigSumUnivEq W n E := by
  rw [bigSum_eq_bigSum_range hE, bigSum_eq_bigSum_range (h.isUniform hE)]
  exact bigSum_eq_bigSum4 fun i hi => h.ofRV_truncMod_eq_ofRV (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indep_truncMod_pDigit (hE : IsUniform fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (truncModAbbrevImp i E) (pDigitOneStructure i E) :=
  indep5 (isUniform_fin_eq_gt_pDigit_comp hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (truncMod_eq_truncMod_iff_lt_pDigit_eq hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem ofRV_paired_truncMod_pDigit {i : ℕ} (hi : i ≤ n) : ofRV W (paired (truncModAbbrevImp i E) (pDigitOneStructure i E)) = ofRV W fun ω α => E α ω := by
  refine ofRV_eq_ofRV3 (fun ω ω' e => Prod.ext (funext fun α => congrArg (truncMod p i) (congrFun e α))
    (funext fun a => congrArg (pDigit p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (bijective_zMod_pow_fin_eq_gt_pDigit n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (truncMod_eq_truncMod_iff_lt_pDigit_eq hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem pred_field_smul_sub {B : Struct4} {x field112 : W.M.F} (hxc : InPolar field112 ∧ B.Supported field112) (hx : B.Supported x) {ϱ : ℝ≥0}
    (h : x ⊞₂ field112 = ϱ • B.top W) : RFiltration.Opposite x (field112 ⊞₂ ϱ • B.sub6 W) ∧ InPolar (field112 ⊞₂ ϱ • B.sub6 W) ∧
      B.Supported (field112 ⊞₂ ϱ • B.sub6 W) ∧
      ∀ u, B.Supported u → ϱ * inner_ u (B.top W) ≤ inner_ u x + inner_ u field112 → RFiltration.Pred64 x (field112 ⊞₂ ϱ • B.sub6 W) u := by
  have opposite2 : ϱ • B.sub6 W ⊞₂ ϱ • B.top W = 0 := smul_zero2 ((eq70 _ _).trans B.opposite2) ϱ
  have par : ∀ u : W.M.F, B.Supported u → MetricCone.Struct39 (ϱ • B.sub6 W) (ϱ • B.top W) u := fun u hu =>
    (MetricCone.Struct39.symm ((B.opposite2.eq_pred_iff u).1 (Struct4.pred_top_sub2 hu))).smul8 ϱ
  have aux482 : RFiltration.Opposite x (field112 ⊞₂ ϱ • B.sub6 W) := by
    rw [RFiltration.Opposite, ← MetricCone.Struct39.eq520 opposite2 (par x hx) (par field112 hxc.2), h, eq70]
    exact opposite2
  refine ⟨aux482, (inPolar_smul_and_inPolar B.opposite2 ⟨B.inPolar.1, B.supported_top.1.existsSupported⟩ ⟨B.inPolar.2, B.supported_top.2.existsSupported⟩ hxc.1
    (Struct4.pred_top_sub2 hxc.2) ϱ).2, (zeroZero_abs_supported_and B).1.box _ hxc.2 _ ((zeroZero_abs_supported_and B).1.smul _ _ B.supported_top.2), fun u hu e => ?_⟩
  have h₁ := inner__add_inner__inner_ u x field112
  have h₂ : inner_ u (ϱ • B.sub6 W) + inner_ u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [aux482.eq_pred_iff, MetricCone.Struct39.inner__add_inner__inner_ opposite2 (par field112 hxc.2) (par u hu)]
  rw [inner__smul_eq_mul_inner_2 _ u (B.top W)] at h₁ h₂
  linarith

theorem pred_bigSum_of_exists_opposite (hE : IsUniform fun ω α => E α ω) {B : Struct4} (hB : B.Is fun ω α => E α ω) :
    ∃ x2, RFiltration.Opposite (bigSumUnivEq W n E) x2 ∧ (InPolar (bigSumUnivEq W n E) ∧ B.Supported (bigSumUnivEq W n E)) ∧
      (InPolar x2 ∧ B.Supported x2) ∧ (∀ y, B.Pred49 W y → RFiltration.Pred64 (bigSumUnivEq W n E) x2 y) ∧
      ∀ i < n, ∀ y, DependsOnRV (fun ω α => pDigit p i (E α ω)) y → RFiltration.Pred64 (bigSumUnivEq W n E) x2 y := by
  obtain ⟨D⟩ := aux457 (W := W)
  obtain ⟨𝒦, h⟩ := flatZero D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, InPolar x ∧ B.Supported x := fun x hx => ⟨h.inPolar x hx, (h.fix x hx).on hB.ge⟩
  have high : (bigSum (Finset.range n) fun i => ofRV W (pDigitOneStructure i E)) ∈ 𝒦 := h.flat.bigSum_mem fun i _ => h.high i
  have sum : bigSumUnivEq W n E ⊞₂ (bigSum (Finset.range n) fun i => ofRV W (pDigitOneStructure i E)) = (n : ℝ≥0) • B.top W := by
    rw [bigSum_eq_bigSum_range hE, ← h.flat.bigSum_eq_bigSum_eq_gt (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      bigSum_eq_bigSum4 fun i hi => (ofRV_paired_eq_ofRV (indep_truncMod_pDigit hE (le i hi))).1.symm.trans (ofRV_paired_truncMod_pDigit (le i hi)),
      bigSum_eq_gt_eq_card_ge_zero, Finset.card_range, hB.top]
  obtain ⟨opposite2, inPolar, field137, pred5⟩ := pred_field_smul_sub (on _ high) (on _ h.fn28).2 sum
  refine ⟨_, opposite2, on _ h.fn28, ⟨inPolar, field137⟩, fun y hy => (pred_and_inner__eq_zero_and_inner_ opposite2 (on _ h.fn28) ⟨inPolar, field137⟩ hy).1, fun i hi y hy => ?_⟩
  refine pred5 y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have h6 : ∀ k ∈ Finset.range n, inner_ y (B.top W) = inner_ y (ofRV W (truncModAbbrevImp k E)) + inner_ y (ofRV W (pDigitOneStructure k E)) := by
    intro k hk
    have ind := indep_truncMod_pDigit hE (le k hk)
    rw [hB.top, ← ofRV_paired_truncMod_pDigit (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := inner__ofRV_paired_eq ind (hy.mono fun ω ω' e => funext fun α =>
        (truncMod_eq_truncMod_iff_lt_pDigit_eq (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := inner__ofRV_paired_eq ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (ofRV_eq_ofRV3 (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [bigSum_eq_bigSum_range hE]
  refine le_trans (le_of_eq ?_) (add_le_add (sum_mem_inner__inner__bigSum y _ _) (sum_mem_inner__inner__bigSum y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl h6]
  simp

end CoreLib.ModP
