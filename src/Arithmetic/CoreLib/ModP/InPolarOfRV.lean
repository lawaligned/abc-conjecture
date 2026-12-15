module

public import Arithmetic.CoreLib.ModP.OppositeOfRVCoordsOnLeSub
public import Arithmetic.CoreLib.ModP.IInfGeZero
import Arithmetic.CoreLib.ModP.InnerEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ Θ : Type}

theorem InPolar.average {x : W.M.F} (h : InPolar x) : x.average = 0 := average_eq_zero h
theorem inPolar12 {x : VarPath CoordIdx} (h : x.IsTame) : InPolar (W.F x) := inPolar4 h
theorem inPolar_ofRV3 {Z : Omega → Γ} (h : Loc Z) : InPolar (ofRV W Z) := inPolar12 (ker_isTame h)
theorem Struct4.inPolar (B : Struct4) : InPolar (B.top W) ∧ InPolar (B.sub6 W) := by
  refine ⟨inPolar12 ?_, (inPolar12 ⟨B.I, VarPath.leSub_tame le_top⟩).g B.g⟩
  rw [Struct4.aux45, ← VarPath.move_eq2]
  exact VarPath.IsTame.move ⟨B.I, VarPath.tame4 le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem inPolar_smul {x x' : W.M.F} (h : InPolar x) (h' : InPolar x') (h'' : InPolar (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, RenSmulEq p → inner_ x p = 0 ∧ inner_ x' p = 0) (a b : ℝ≥0) : InPolar (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [inner__eq_inner_] at this ⊢
  exact (inner__smul_eq_zero ((inner__eq_inner_ _ _).trans (h0 p hp).1) ((inner__eq_inner_ _ _).trans (h0 p hp).2) this a b).le

private theorem struct57 {a a' x : W.M.F} (h : RFiltration.Opposite a a') (hx : RFiltration.Pred64 a a' x) : Struct39 a a' x :=
  (h.eq_pred_iff x).1 hx
private theorem inner__smul_eq_inner_4 {a a' x p : W.M.F} (h : RFiltration.Opposite a a') (hx : Struct39 a a' x) (hp : Struct39 a a' p) (c : ℝ≥0) :
    inner_ (x ⊞₂ c • a) p = inner_ x p + c * inner_ a p := by
  rw [inner__eq_inner_, Struct39.inner__add_inner__inner_ (smul_zero2 h c) (hx.smul8 c) (hp.smul8 c), inner__smul_eq_mul_inner_2, inner__eq_inner_ p, inner__eq_inner_ p]
theorem Eq7.inPolar {Ξ f3 x y : W.M.F} (o1 : RFiltration.Opposite Ξ f3) (hy : RFiltration.Pred64 Ξ f3 y) (h : Eq7 Ξ x y) (hN : InPolar y)
    (hk : ∀ p : W.M.F, RenSmulEq p → RFiltration.Pred64 Ξ f3 p ∧ inner_ Ξ p = 0) (t : ℝ≥0) : InPolar (x ⊞₂ t • Ξ) := fun p hp => by
  have elimZeroEq3 := struct57 o1 hy
  have aux25 : RFiltration.Pred64 Ξ f3 (y ⊞₂ t • Ξ) := (o1.eq_pred_iff _).2 (Struct39.box o1 elimZeroEq3 ((struct50 o1).smul t))
  have imp2 : iInfGeZero Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendsto_ge_zero_eq2 Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendsto_ge_zero_eq2 Ξ _ _) ?_
    simpa only [smul_eq_add_smul6, Function.comp_def] using lim
  have := inner__le_inner__add_iInf_mul_nrm (x := x ⊞₂ t • Ξ) o1 aux25 (hk p hp).1
  rw [imp2, zero_mul, add_zero, inner__smul_eq_inner_4 o1 elimZeroEq3 (struct57 o1 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem indic {I : Finset CoordIdx} {U : W.M.Sub Unit} (hU : U ∈ absExistsAnd VarPath.IsTame W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : MemExistsAbsExists W I S) :
    FinSystem.dimOf (M := W.M) (S ⊓ LatticeSystem.Sub.pow ι U) = FinSystem.dimOf S * FinSystem.dimOf U := dimOf_eq_pow_eq hU hS
theorem inner__eq_zero20 {B : Struct4} {x y : W.M.F} (hN : InPolar x) (hx : B.Supported x) (hy : B.Pred49 W y) : inner_ x y = 0 := by
  rw [← inner_SmulEqInner_ B.g⁻¹, inner__eq_zero11 (hN.g _) hx hy]
theorem inner__eq_zero22 {I I' : Finset CoordIdx} (hd : Disjoint I I') {x y : W.M.F} (hN : InPolar x) (hx : SupportedIn I x)
    (hy : SupportedIn I' y) : inner_ x y = 0 := inner__eq_zero11 hN hx (hy.offPart hd)
theorem inner__eq_zero8 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x)
    (hy : DependsOnRV Z' y) : inner_ x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.aux426
  inner__eq_zero20 hN (hx.on hB) (hy.offPart hB')
omit [W.IsDense] in
private theorem RenSmulEq.supportedIn5 {p : W.M.F} (hp : RenSmulEq p) : SupportedIn ∅ p := fun g _ _ _ => hp g
private theorem RenSmulEq.offPart {p : W.M.F} (hp : RenSmulEq p) (B : Struct4) : B.Pred49 W p := by
  rw [Struct4.Pred49, hp]
  exact hp.supportedIn5.offPart (Finset.disjoint_empty_right _)
theorem InPolar.inner__eq_zero3 {x p : W.M.F} (hN : InPolar x) (hx : ExistsSupportedInDef x) (hp : RenSmulEq p) : inner_ x p = 0 :=
  let ⟨I, hI⟩ := hx
  inner__eq_zero22 (Finset.disjoint_empty_right I) hN hI hp.supportedIn5
omit [W.IsDense] in
private theorem zeroZero_range_ge_zero (x : W.M.F) : ZeroZero (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, MetricCone.zero_ge_zero_smul x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_eq_add_smul5 a b x).symm⟩
private theorem smul_pow_eq_smul_pow {B : Struct4} {x y y' : W.M.F} (hN : InPolar x) (hx : B.Supported x) (hy : B.Pred49 W y) (hy' : B.Pred49 W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    inner_ (a • x ⊞₂ y) (b • x ⊞₂ y') = inner_ (a • x) (b • x) + inner_ y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  dist_pow_eq_dist6 (zeroZero_range_ge_zero x) B.zeroZero_abs_pred_and.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [inner__smul_eq_mul_inner_, inner__eq_zero20 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem inner__eq_inner_6 {B : Struct4} {x y u : W.M.F} (hN : InPolar x) (hx : B.Supported x) (hy : B.Pred49 W y) (hu : B.Pred49 W u) :
    inner_ (x ⊞₂ y) u = inner_ y u := by simpa using (smul_pow_eq_smul_pow hN hx hy hu 1 0).2.1
theorem dist_eq_dist_and {B : Struct4} {x y y' : W.M.F} (hN : InPolar x) (hx : B.Supported x) (hy : B.Pred49 W y) (hy' : B.Pred49 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (smul_pow_eq_smul_pow hN hx hy hy' 1 1).1),
    by simpa using (smul_pow_eq_smul_pow hN hx hy hy' 1 0).2.2.symm⟩
theorem dist_eq_dist_and_eq {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x)
    (hy : DependsOnRV Z' y) (hy' : DependsOnRV Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.aux426
  dist_eq_dist_and hN (hx.on hB) (hy.offPart hB') (hy'.offPart hB')
theorem inPolar6 {B : Struct4} {x y : W.M.F} (hN : InPolar x) (hx : B.Supported x) (hy : B.Pred49 W y) (hN' : InPolar y) :
    InPolar (x ⊞₂ y) := fun p hp => (inner__eq_inner_6 hN hx hy (hp.offPart B)).trans_le (hN' p hp)
theorem projAbs_eq_projAbs_and {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x)
    (hy : DependsOnRV Z' y) : projAbsRenSmul (x ⊞₂ y) = projAbsRenSmul y ∧ (InPolar y → InPolar (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.aux426
  ⟨proj_eq_proj2 zeroZero_abs_renSmul_and.1 zeroZero_abs_renSmul_and.2 fun _ hp => inner__eq_inner_6 hN (hx.on hB) (hy.offPart hB') (RenSmulEq.offPart hp B),
    inPolar6 hN (hx.on hB) (hy.offPart hB')⟩
theorem dist_pow_eq_dist5 {B : Struct4} {𝒦 : Set W.M.F} (h6 : ZeroZero 𝒦) (hN : ∀ x ∈ 𝒦, InPolar x ∧ B.Supported x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.Pred49 W y) (hy' : B.Pred49 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_ (x ⊞₂ y) (x' ⊞₂ y') = inner_ x x' + inner_ y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_pow_eq_dist6 h6 B.zeroZero_abs_pred_and.1 (fun x hx _ hy => inner__eq_zero20 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem dist_pow_eq_dist4 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : InPolar x) (hN' : InPolar x')
    (i1 : InPolar (x ⊞₂ x')) (hx : DependsOnRV Z x) (hx' : DependsOnRV Z x') (hy : DependsOnRV Z' y) (hy' : DependsOnRV Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_ (x ⊞₂ y) (x' ⊞₂ y') = inner_ x x' + inner_ y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.aux426
  have flat := zeroMem_abs_exists_ge x x'
  refine dist_pow_eq_dist5 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.offPart hB')
    (hy'.offPart hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨inPolar_smul hN hN' i1 (fun p hp => ⟨hN.inner__eq_zero3 (hx.existsSupported h.1) hp, hN'.inner__eq_zero3 (hx'.existsSupported h.1) hp⟩) a b,
    (zeroZero_abs_supported_and B).1.box _ ((zeroZero_abs_supported_and B).1.smul a _ (hx.on hB)) _ ((zeroZero_abs_supported_and B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem disjoint_and_supportedIn_inv {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} (h : LocAndPrOf Z) :
    ∃ B : σ → Struct4, ∀ α, (∀ x : W.M.F, DependsOnRV (Z α) x → (B α).Supported x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, DependsOnRV (Z β) x → ∃ J, Disjoint (B α).I J ∧ SupportedIn J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.and_permute
  have on : ∀ α (x : W.M.F), DependsOnRV (Z α) x → SupportedIn (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).supportedIn5 (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def mapFoldrZero {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem smul_mapFoldr_eq_mapFoldr {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • mapFoldrZero l u = mapFoldrZero l fun α => c • u α := by
  induction l with
  | nil => exact MetricCone.smul_zero_eq_zero c
  | cons a l ih => exact (smul_eq_smul c (u a) (mapFoldrZero l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem mapFoldr_mem {σ : Type} {𝒦 : Set W.M.F} (h : ZeroZero 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : mapFoldrZero l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem mem_imp_mapFoldr_eq {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → mapFoldrZero l u = u a) ∧ (a ∉ l → mapFoldrZero l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : mapFoldrZero (b :: l) u = u b ⊞₂ mapFoldrZero l u := rfl
    rcases eq_or_ne b a with rfl | h8
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, zero_eq], by simp⟩
    · simpa [e, hu b h8, h8.symm] using ih hl

private theorem inPolar_mapFoldr_and_dist {σ : Type} {B : σ → Struct4} {𝒦 : σ → Set W.M.F} (h6 : ∀ α, ZeroZero (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InPolar x ∧ (B α).Supported x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).Pred49 W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    InPolar (mapFoldrZero l x) ∧ dist (mapFoldrZero l x) (mapFoldrZero l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      inner_ (mapFoldrZero l x) (mapFoldrZero l x') = (l.map fun α => inner_ (x α) (x' α)).sum ∧
      mapFoldrZero l x ⊞₂ mapFoldrZero l x' = mapFoldrZero l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (inner__zero_eq_zero4 p).le, by simp [mapFoldrZero], inner__zero_eq_zero4 _, zero_eq _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have Pred41 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).Pred49 W (mapFoldrZero l u) := fun u hu =>
      mapFoldr_mem (B a).zeroZero_abs_pred_and.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := dist_pow_eq_dist5 (h6 a) (hN a) (hx a) (hx' a) (Pred41 x hx) (Pred41 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨inPolar6 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (Pred41 x hx) i₁, p₁, p₂, p₃⟩

private theorem inPolar_bigSum_univ_and {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} (h : LocAndPrOf Z)
    {𝒦 : σ → Set W.M.F} (h6 : ∀ α, ZeroZero (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InPolar x ∧ DependsOnRV (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    InPolar (bigSum Finset.univ x) ∧ dist (bigSum Finset.univ x) (bigSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      inner_ (bigSum Finset.univ x) (bigSum Finset.univ x') = ∑ α, inner_ (x α) (x' α) ∧
      bigSum Finset.univ x ⊞₂ bigSum Finset.univ x' = bigSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := disjoint_and_supportedIn_inv (W := W) h
  simp only [← Finset.sum_map_toList]
  exact inPolar_mapFoldr_and_dist h6 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, tendstoAtTop⟩ := (hB α).2 β hβ y (hN β y hy).2; tendstoAtTop.offPart hd) hx hx'
    (Finset.nodup_toList _)

private theorem zeroZero_abs_exists_imp {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} (h : LocAndPrOf Z)
    {𝒦 : σ → Set W.M.F} (h6 : ∀ α, ZeroZero (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InPolar x ∧ DependsOnRV (Z α) x) :
    ZeroZero {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = bigSum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • bigSum Finset.univ x = bigSum Finset.univ fun α => c • x α :=
    fun c x => smul_mapFoldr_eq_mapFoldr _ x c
  refine ⟨⟨fun _ => 0, fun α => (h6 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (h6 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (h6 α).box _ (hx α) _ (hx' α), (inPolar_bigSum_univ_and h h6 hN hx hx').2.2.2⟩

theorem inPolar_bigSum_univ_and_dist_bigSum_univ {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} {Z' : Omega → Δ} (h : LocAndPrOf Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h6 : ∀ α, ZeroZero (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InPolar x ∧ DependsOnRV (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : DependsOnRV Z' y) (hy' : DependsOnRV Z' y') :
    InPolar (bigSum Finset.univ x) ∧
    dist (bigSum Finset.univ x ⊞₂ y) (bigSum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    inner_ (bigSum Finset.univ x ⊞₂ y) (bigSum Finset.univ x' ⊞₂ y') = ∑ α, inner_ (x α) (x' α) + inner_ y y' ∧
    bigSum Finset.univ x ⊞₂ bigSum Finset.univ x' = bigSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.aux426
  obtain ⟨i₁, i₂, i₃, i₄⟩ := inPolar_bigSum_univ_and h h6 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = bigSum Finset.univ x}, InPolar z ∧ B.Supported z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(inPolar_bigSum_univ_and h h6 hN hu hu).1, (zeroZero_abs_supported_and B).1.bigSum fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := dist_pow_eq_dist5 (zeroZero_abs_exists_imp h h6 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.offPart hB') (hy'.offPart hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem zeroMem_and_mem_and_mem_inPolar {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} (h : LocAndPrOf Z) {x : σ → W.M.F}
    (hx : ∀ α, InPolar (x α) ∧ DependsOnRV (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InPolar y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, InPolar y ∧ DependsOnRV (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (zeroZero_abs_dependsOnRV_and (Z α)).1.smul c _ (hx α).2⟩
  have fn201 := fun α => zeroZero_range_ge_zero (x α)
  have cone := zeroZero_abs_exists_imp h fn201 hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, fn94, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(inPolar_bigSum_univ_and h fn201 hN hu fn94).2.2.2, (inPolar_bigSum_univ_and h fn201 hN hw fun α => (fn201 α).box _ (hu α) _ (fn94 α)).2.2.1,
      (inPolar_bigSum_univ_and h fn201 hN hw hu).2.2.1, (inPolar_bigSum_univ_and h fn201 hN hw fn94).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := fn94 α
    rw [← ha, ← hb, smul_eq_add_smul5, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (fn201 β).zero]
    · exact (((mem_imp_mapFoldr_eq (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (inPolar_bigSum_univ_and h fn201 hN hu hu).1
theorem pred_and_inner__eq_zero_and_inner_ {B : Struct4} {a a' y : W.M.F} (h : RFiltration.Opposite a a') (ha : InPolar a ∧ B.Supported a) (ha' : InPolar a' ∧ B.Supported a')
    (hy : B.Pred49 W y) : RFiltration.Pred64 a a' y ∧ inner_ a y = 0 ∧ inner_ a' y = 0 := by
  have e := inner__eq_zero20 ha.1 ha.2 hy
  have e' := inner__eq_zero20 ha'.1 ha'.2 hy
  exact ⟨(h.eq_pred_iff y).2 (by rw [inner__eq_inner_ y, inner__eq_inner_ y, e, e', add_zero]), e, e'⟩
theorem pred_and_inner__eq {a a' p : W.M.F} (h : RFiltration.Opposite a a') (ha : InPolar a ∧ ExistsSupportedInDef a) (ha' : InPolar a' ∧ ExistsSupportedInDef a')
    (hp : RenSmulEq p) : RFiltration.Pred64 a a' p ∧ inner_ a p = 0 ∧ inner_ a' p = 0 := by
  have e := ha.1.inner__eq_zero3 ha.2 hp
  have e' := ha'.1.inner__eq_zero3 ha'.2 hp
  exact ⟨(h.eq_pred_iff p).2 (by rw [inner__eq_inner_ p, inner__eq_inner_ p, e, e', add_zero]), e, e'⟩
theorem inPolar_smul_and_inPolar {a a' x : W.M.F} (h : RFiltration.Opposite a a') (ha : InPolar a ∧ ExistsSupportedInDef a) (ha' : InPolar a' ∧ ExistsSupportedInDef a')
    (hx : InPolar x) (hk : RFiltration.Pred64 a a' x) (c : ℝ≥0) : InPolar (x ⊞₂ c • a) ∧ InPolar (x ⊞₂ c • a') := by
  have h' : RFiltration.Opposite a' a := (eq70 a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := pred_and_inner__eq h ha ha' hp
  · rw [inner__smul_eq_inner_4 h (struct57 h hk) (struct57 h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [inner__smul_eq_inner_4 h' (struct57 h hk).symm (struct57 h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem aux6 {B : Struct4} {x field112 : W.M.F} (hx : InPolar x ∧ B.Supported x) (hxc : InPolar field112 ∧ B.Supported field112) (h : x ⊞₂ field112 = B.top W) :
    RFiltration.Opposite x (field112 ⊞₂ B.sub6 W) ∧ InPolar (field112 ⊞₂ B.sub6 W) ∧ B.Supported (field112 ⊞₂ B.sub6 W) ∧
    ∀ u, B.Supported u → (RFiltration.Pred64 x (field112 ⊞₂ B.sub6 W) u ↔ inner_ u (B.top W) ≤ inner_ u x + inner_ u field112) := by
  have opposite2 : B.sub6 W ⊞₂ B.top W = 0 := (eq70 _ _).trans B.opposite2
  have par : ∀ u : W.M.F, B.Supported u → Struct39 (B.sub6 W) (B.top W) u := fun u hu =>
    (struct57 B.opposite2 (Struct4.pred_top_sub2 hu)).symm
  have aux482 : RFiltration.Opposite x (field112 ⊞₂ B.sub6 W) := by
    rw [RFiltration.Opposite, ← Struct39.eq520 opposite2 (par x hx.2) (par field112 hxc.2), h]
    exact B.opposite2
  refine ⟨aux482, ?_, (zeroZero_abs_supported_and B).1.box _ hxc.2 _ B.supported_top.2, fun u hu => ?_⟩
  · simpa using (inPolar_smul_and_inPolar B.opposite2 ⟨B.inPolar.1, B.supported_top.1.existsSupported⟩ ⟨B.inPolar.2, B.supported_top.2.existsSupported⟩ hxc.1
      (Struct4.pred_top_sub2 hxc.2) 1).2
  · have h₁ := inner__add_inner__inner_ u x field112
    have h₂ : inner_ u (B.sub6 W) + inner_ u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [aux482.eq_pred_iff, Struct39.inner__add_inner__inner_ opposite2 (par field112 hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem inPolar5 (h : FinsetDisjointImp VarPath.IsTame W.F) {x : W.M.F} (hx : x.average = 0) : InPolar x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.exists2 W.fn143 Unit := fun S =>
    FieldSystem.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.average2.aux30 p.average := by rw [RFiltration.average2, RFiltration.aux_eq_aux_add, neg_add_cancel, RFiltration.aux_zero_eq2]
  rw [e, W.average_eq_zero3 h dense p hp, RFiltration.inner__aux_eq_inner__add_mul_average, hx, inner__zero_eq_zero3, mul_zero, add_zero]

end CoreLib.ModP
