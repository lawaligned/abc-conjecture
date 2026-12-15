module

public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2
import Arithmetic.CoreLib.ModP.DistProjPowEq
import Arithmetic.CoreLib.ModP.RenIFinset
import Arithmetic.CoreLib.ModP.FactorsThruPaired

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X]
structure ZeroZero (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def aux14 (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => aux14 u i ⊞₂ u i
def geZeroInv (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • aux14 u N
def bigSum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def inclOf (u : ℕ → X) (N : ℕ) : X := structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def fn162 (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem aux_eq_aux7 (u : ℕ → X) (N : ℕ) : aux14 u N = MetricCone.aux14 u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [aux14, MetricCone.aux14, ih]
private theorem geZero_add_one_eq (u : ℕ → X) (n : ℕ) : geZeroInv u (n + 1) = absZeroEq7 u n := by
  rw [geZeroInv, aux_eq_aux7, absZero_eq_ge_zero_add_one_inv, Nat.cast_succ]

theorem ZeroZero.isClosedConvex {𝒦 : Set X} (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) : IsClosedConvex 𝒦 :=
  ⟨hc, memIcc2 h.smul h.box, 0, h.zero⟩
theorem ZeroZero.closure2 {𝒦 : Set X} (h : ZeroZero 𝒦) : ZeroZero (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (MetricCone.continuous_ge_zero_eq_gt_one_smul.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ continuous_eq_gt_one hx hy h.box⟩
theorem zeroZero_abs_zero_le (u : X) : ZeroZero {x | 0 ≤ inner_ u x} ∧ IsClosed {x | 0 ≤ inner_ u x} :=
  ⟨⟨(inner__zero_eq_zero3 u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (inner__smul_eq_mul_inner_2 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (inner__add_inner__inner_ u x y)⟩,
    isClosed_le continuous_const (continuous_eq_gt_inner__one.comp (.prodMk_right u))⟩
theorem proj_mem_and_inner_ {𝒦 : Set X} (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ inner_ z (proj 𝒦 z) = nrm (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, inner_ z u ≤ inner_ (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, inner_ z u - nrm u ^ 2 / 2 ≤ nrm (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ nrm (proj 𝒦 z) ^ 2 - (2 * inner_ z u - nrm u ^ 2) := by
  obtain ⟨self, le⟩ := inner__proj_eq_nrm_proj_pow_and (h.isClosedConvex hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ nrm (proj 𝒦 z) ^ 2 - (2 * inner_ z u - nrm u ^ 2) := fun u hu => by
    rw [dist_pow_eq_pow_add, inner__eq_inner_ u]
    linarith [le u hu]
  exact ⟨proj_mem (h.isClosedConvex hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem proj_eq_proj2 {𝒦 : Set X} (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, inner_ z u = inner_ z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, imp2⟩ := proj_mem_and_inner_ h hc z
  obtain ⟨mem', self', -, -, distFrobIterInv⟩ := proj_mem_and_inner_ h hc z'
  have h₁ := imp2 _ mem'
  have h₂ := distFrobIterInv _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem inclOf_mem (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), inner_ (u i) z) / (N + 1) ≤ inner_ (inclOf u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (inclOf u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), nrm (u i) ^ 2) / (N + 1) - nrm (inclOf u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (inclOf u N) (inclOf u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, IsClosedConvex 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → inclOf u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := sum_mem_mul_inner__le_inner__structureEq _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ dist_structureEq_le_sum_mem_mul_dist _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => structureEq_mem _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (inclOf u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * nrm (inclOf u N) ^ 2 +
      1 / (N + 1 : ℝ) * nrm (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * inner_ (u i) (inclOf u N)) := fun i => by
    rw [dist_pow_eq_pow_add, inner__eq_inner_]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = nrm (inclOf u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * inner_ (u i) (structureEqMemDecidableEq _ _ u)) = _
  rw [self]; ring
theorem sum_mem_range_inner__le_inner__aux (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, inner_ z (u i) ≤ inner_ z (aux14 u N) :=
  aux_eq_aux7 u N ▸ MetricCone.sum_mem_range_inner__le_inner__aux z u N
theorem sum_mem_inner__inner__bigSum {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, inner_ z (u i) ≤ inner_ z (bigSum s u) := by
  rw [← Finset.sum_map_toList, bigSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (inner__add_inner__inner_ z _ _)
theorem dist_geZero_le (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (geZeroInv u N) (geZeroInv u' N) ≤ δ := by
  cases N with
  | zero => simpa [geZeroInv, aux14] using h0
  | succ n =>
    rw [geZero_add_one_eq, geZero_add_one_eq]
    exact dist_absZero_le n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem ZeroZero.bigSum {𝒦 : Set X} (h : ZeroZero 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    bigSum s u ∈ 𝒦 := NSOneAndImp.foldr_zero_mem h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem dist_bigSum_le_sum_mem_dist {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (bigSum s u) (bigSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, bigSum, bigSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (dist_dist2 _ _ _ _).trans (add_le_add_right ih _)
theorem bigSum_insert_eq_bigSum {𝒦 : Set X} (h : ZeroMemSmulGeZero 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : bigSum (insert a s) u = u a ⊞₂ bigSum s u :=
  NSOneAndImp.foldr_zero_eq_foldr h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem one_one2 {S2 S3 S4 : Set X} (h₀ : ZeroZero S2) (c₀ : IsClosed S2) (h₁ : ZeroZero S3) (c₁ : IsClosed S3)
    (h₂ : ZeroZero S4) (c₂ : IsClosed S4) (h : ∀ y ∈ S4, proj S3 y ∈ S2) (u : X) :
    nrm (proj S3 u) ^ 2 + nrm (proj S4 u) ^ 2 ≤ nrm u ^ 2 + nrm (proj S2 u) ^ 2 := by
  have four := dist_proj_pow_le_dist_proj_pow (h₁.isClosedConvex c₁) u (proj S4 u)
  have imp2 := pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist (h₀.isClosedConvex c₀) u (h _ (proj_mem (h₂.isClosedConvex c₂) u))) 2
  rw [NSOneAndImp.dist_proj_pow_eq (h₁.isClosedConvex c₁) h₁.smul, NSOneAndImp.dist_proj_pow_eq (h₂.isClosedConvex c₂) h₂.smul] at four
  rw [NSOneAndImp.dist_proj_pow_eq (h₀.isClosedConvex c₀) h₀.smul] at imp2
  linarith
end Cone

section G
variable {X : Type} [MulAction Ren X] {Γ Δ Θ : Type}
def DependsOnRV (Z : Omega → Γ) (y : X) : Prop := ∀ g : Ren, permute g Z = Z → g • y = y
def RenSmulEq (y : X) : Prop := ∀ g : Ren, g • y = y
def SupportedIn (I : Finset CoordIdx) (y : X) : Prop :=
  ∀ (g : Ren) (I' : Finset CoordIdx), Renaming g.1 I' → Disjoint I I' → g • y = y
def Struct4.Supported (B : Struct4) (y : X) : Prop := SupportedIn B.I (B.g⁻¹ • y)
def ExistsSupportedInDef (y : X) : Prop := ∃ I, SupportedIn I y
def ExistsDependsOnRVCoordsOn (y : X) : Prop := ∃ I, DependsOnRV (coordsOn I) y
def Eqv [Fintype Γ] (x : (Omega → Γ) → X) : Prop := ∀ (g : Ren) (E : Omega → Γ), IsUniform E → g • x E = x (permute g E)
open Classical in
def existsRenPermute (E₀ : Omega → Γ) (y : X) (E : Omega → Γ) : X := if h : ∃ g : Ren, permute g E₀ = E then h.choose • y else y

private theorem smul_eq_of_supported_iff (B : Struct4) (y : X) : B.Supported y ↔ ∀ g : Ren, NSOneAndImp.OneAndImp B.aux45 B.moveOneOffPart g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := NSOneAndImp.oneAnd_ofCoords_offPart_iff.1 ((NSOneAndImp.oneAnd_move_one_move B.g g).1 hg)
    simpa using NSOneAndImp.smul_eq_smul16 (h _ I' hI' hd)
  · intro h g I' hg hd
    refine NSOneAndImp.smul_eq_smul16 (h _ ((NSOneAndImp.oneAnd_move_one_move B.g _).2 (NSOneAndImp.oneAnd_ofCoords_offPart_iff.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem DependsOnRV.mono {Z : Omega → Γ} {Z' : Omega → Δ} {y : X} (h : DependsOnRV Z y) (eqGt5 : FactorsThru Z Z') : DependsOnRV Z' y :=
  fun g hg => h g (NSOneAndImp.permute_eq6 eqGt5 hg)
theorem DependsOnRV.smul {Z : Omega → Γ} {y : X} (h : DependsOnRV Z y) (g : Ren) : DependsOnRV (permute g Z) (g • y) :=
  fun k hk => NSOneAndImp.smul_eq_smul16 (h _ (by rw [NSOneAndImp.permute_mul_eq_permute, NSOneAndImp.permute_mul_eq_permute, hk, NSOneAndImp.permute_inv_permute_eq]))
theorem RenSmulEq.dependsOnRV {y : X} (h : RenSmulEq y) (Z : Omega → Γ) : DependsOnRV Z y := fun g _ => h g
theorem DependsOnRV.existsDepends {Z : Omega → Γ} {y : X} (h : DependsOnRV Z y) (eqGt5 : Loc Z) : ExistsDependsOnRVCoordsOn y :=
  eqGt5.imp fun _ hI => h.mono (NSOneAndImp.factorsThru_coordsOn hI)
theorem DependsOnRV.supportedIn5 {Z : Omega → Γ} {y : X} (h : DependsOnRV Z y) {I : Finset CoordIdx} (eqGt5 : DependsOn Z (I : Set CoordIdx)) :
    SupportedIn I y := fun g _ hg hd => h g (Renaming.permute_eq4 hg hd.symm eqGt5)
theorem DependsOnRV.on {Z : Omega → Γ} {y : X} (h : DependsOnRV Z y) {B : Struct4} (eqGt5 : B.LeKerDef Z) : B.Supported y :=
  (smul_eq_of_supported_iff B y).2 fun g hg => h g (permute_eq_iff_mem.2 fun ω => eqGt5 (hg.1 ω))
theorem SupportedIn.mono {I J : Finset CoordIdx} {y : X} (h : SupportedIn I y) (tendstoAtTop : I ⊆ J) : SupportedIn J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left tendstoAtTop)
theorem SupportedIn.aux65 {I I₁ I₂ : Finset CoordIdx} {y : X} (h : SupportedIn (I ∪ I₁) y) {g : Ren} (hg : ExistsImpPerm g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : SupportedIn (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := NSOneAndImp.disjoint_i'' hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact NSOneAndImp.smul_eq_smul16 (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem SupportedIn.renaming {I : Finset CoordIdx} {y : X} (h : SupportedIn I y) {g : Ren} (hg : Renaming g.1 I) :
    SupportedIn I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← NSOneAndImp.mul_eq_mul4 hg hk hd, mul_smul, h k I' hk hd]
theorem Struct4.Supported.existsSupported {B : Struct4} {y : X} (h : B.Supported y) : ExistsSupportedInDef y := by
  obtain ⟨J, tendstoAtTop⟩ := B.g.2
  have := (SupportedIn.mono h (Finset.subset_union_left (s₂ := J))).renaming (tendstoAtTop.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem DependsOnRV.existsSupported {Z : Omega → Γ} {y : X} (h : DependsOnRV Z y) (eqGt5 : Loc Z) : ExistsSupportedInDef y := eqGt5.imp fun _ hI => h.supportedIn5 hI
theorem Struct4.iff2 {B B' : Struct4} (h : B.aux45 = B'.aux45) (h' : B.moveOneOffPart = B'.moveOneOffPart) (y : X) : B.Supported y ↔ B'.Supported y := by
  rw [smul_eq_of_supported_iff, smul_eq_of_supported_iff, h, h']
theorem Eqv.dependsOnRV [Fintype Γ] {x : (Omega → Γ) → X} (h : Eqv x) {E : Omega → Γ} (hE : IsUniform E) : DependsOnRV E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (Omega → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : CardDivEq f) :
    Eqv fun E : Omega → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem existsRen_permute_eq_smul {E₀ : Omega → Γ} {y : X} (h : DependsOnRV E₀ y) (g : Ren) : existsRenPermute E₀ y (permute g E₀) = g • y := by
  have ex : ∃ k : Ren, permute k E₀ = permute g E₀ := ⟨g, rfl⟩
  have keep : permute (g⁻¹ * ex.choose) E₀ = E₀ := by rw [NSOneAndImp.permute_mul_eq_permute, ex.choose_spec, NSOneAndImp.permute_inv_permute_eq]
  rw [existsRenPermute, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem eqv_existsRen_and_existsRen [Fintype Γ] {E₀ : Omega → Γ} {y : X} (h₀ : IsUniform E₀) (h : DependsOnRV E₀ y) :
    Eqv (existsRenPermute E₀ y) ∧ existsRenPermute E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (existsRen_permute_eq_smul h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← NSOneAndImp.permute_mul_eq_permute, existsRen_permute_eq_smul h, existsRen_permute_eq_smul h, mul_smul]

variable [MetricSpace X] [MetricCone X] [Convexity X]
def condProj (Z : Omega → Γ) (u : X) : X := proj {y | DependsOnRV Z y} u
def projAbsRenSmul (u : X) : X := proj {y | RenSmulEq y} u
def projAbsSupportedIn (I : Finset CoordIdx) (u : X) : X := proj {y | SupportedIn I y} u
def InPolar (x : X) : Prop := ∀ p : X, RenSmulEq p → inner_ x p ≤ 0

variable [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem smul_zero_eq_zero3 (g : Ren) : g • (0 : X) = 0 := by
  rw [← MetricCone.zero_ge_zero_smul (0 : X), smul_comm, MetricCone.zero_ge_zero_smul, MetricCone.zero_ge_zero_smul]
theorem smulEqSmul (g : Ren) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  eq312 (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem inner_SmulEqInner_ (g : Ren) (x y : X) : inner_ (g • x) (g • y) = inner_ x y :=
  inner__eq_inner_7 (isometry_smul X g) (smul_zero_eq_zero3 g) x y
theorem smul_bigSum_eq_bigSum (g : Ren) {σ : Type} (s : Finset σ) (u : σ → X) : g • bigSum s u = bigSum s fun i => g • u i := by
  rw [bigSum, bigSum]
  induction s.toList with
  | nil => exact smul_zero_eq_zero3 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smulEqSmul, ih]
theorem smul_proj_eq_proj_smul (g : Ren) {𝒦 : Set X} (h : IsClosedConvex 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  proj_eq_proj3 (isometry_smul X g) h u
theorem zeroZero_abs_mem_smul (S : Set Ren) : ZeroZero {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => smul_zero_eq_zero3 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [smulEqSmul, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem zeroZero_abs_dependsOnRV_and (Z : Omega → Γ) : ZeroZero {y : X | DependsOnRV Z y} ∧ IsClosed {y : X | DependsOnRV Z y} := zeroZero_abs_mem_smul {g | permute g Z = Z}
theorem zeroZero_abs_renSmul_and : ZeroZero {y : X | RenSmulEq y} ∧ IsClosed {y : X | RenSmulEq y} := by
  simpa [RenSmulEq] using zeroZero_abs_mem_smul (X := X) Set.univ
theorem zeroZero_abs_supportedIn_and (I : Finset CoordIdx) : ZeroZero {y : X | SupportedIn I y} ∧ IsClosed {y : X | SupportedIn I y} := by
  have e : {y : X | SupportedIn I y} = {y | ∀ g ∈ {g : Ren | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ zeroZero_abs_mem_smul _
theorem zeroZero_abs_supported_and (B : Struct4) : ZeroZero {y : X | B.Supported y} ∧ IsClosed {y : X | B.Supported y} := by
  simp only [smul_eq_of_supported_iff]
  exact zeroZero_abs_mem_smul {g | NSOneAndImp.OneAndImp B.aux45 B.moveOneOffPart g}
private theorem isClosedConvex3 (Z : Omega → Γ) : IsClosedConvex {y : X | DependsOnRV Z y} := (zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2
private theorem isClosedConvex_abs_supportedIn (I : Finset CoordIdx) : IsClosedConvex {y : X | SupportedIn I y} :=
  (zeroZero_abs_supportedIn_and I).1.isClosedConvex (zeroZero_abs_supportedIn_and I).2
private theorem nrm_smul_eq_nrm (g : Ren) (x : X) : nrm (g • x) = nrm x := by rw [nrm, nrm, ← dist_smul g x 0, smul_zero_eq_zero3]
private theorem smul_proj_eq_proj {g : Ren} {𝒦 : Set X} (h : IsClosedConvex 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (smul_proj_eq_proj_smul g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem proj_smul_eq_proj {g : Ren} {𝒦 : Set X} (h : IsClosedConvex 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← smul_proj_eq_proj h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (proj_mem h u)]
theorem smul_condProj_eq_condProj (g : Ren) (Z : Omega → Γ) (u : X) : g • condProj Z u = condProj (permute g Z) (g • u) := by
  refine (smul_proj_eq_proj_smul g (isClosedConvex3 Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact DependsOnRV.smul hx g
  · exact ⟨g⁻¹ • y, NSOneAndImp.permute_inv_permute_eq g Z ▸ DependsOnRV.smul hy g⁻¹, smul_inv_smul g y⟩
theorem projAbs_smul_eq_projAbs_and_smul_projAbs (g : Ren) (u : X) : projAbsRenSmul (g • u) = projAbsRenSmul u ∧ g • projAbsRenSmul u = projAbsRenSmul u :=
  have cc := (zeroZero_abs_renSmul_and (X := X)).1.isClosedConvex zeroZero_abs_renSmul_and.2
  ⟨proj_smul_eq_proj cc (fun _ hy => hy g) u, proj_mem cc u g⟩
theorem condProj_eq_condProj {Z : Omega → Γ} {Z' : Omega → Δ} (h : FactorsThru Z Z') (h' : FactorsThru Z' Z) (u : X) : condProj Z u = condProj Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => DependsOnRV.mono hy h, fun hy => DependsOnRV.mono hy h'⟩)
theorem condProj_eq_gt_eq (c : Γ) (u : X) : condProj (fun _ => c) u = projAbsRenSmul u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => RenSmulEq.dependsOnRV hy _⟩)
theorem inPolar_iff_projAbs_eq (x : X) : InPolar x ↔ projAbsRenSmul x = 0 := by
  obtain ⟨mem, self, le, -⟩ := proj_mem_and_inner_ (zeroZero_abs_renSmul_and (X := X)).1 zeroZero_abs_renSmul_and.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | RenSmulEq y} x = 0 from h] using le p hp⟩
  exact nrm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem InPolar.g {x : X} (h : InPolar x) (g : Ren) : InPolar (g • x) :=
  fun p hp => by rw [← hp g, inner_SmulEqInner_]; exact h p hp
theorem InPolar.smul {x : X} (h : InPolar x) (c : ℝ≥0) : InPolar (c • x) :=
  fun p hp => (inner__smul_eq_mul_inner_ c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem isClosed_abs_inPolar : IsClosed {x : X | InPolar x} := by
  simp only [InPolar, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (continuous_eq_gt_inner__one.comp (.prodMk_left p)) continuous_const

structure DisjointUnionPairwise (I I₁ : Finset CoordIdx) (σ : ℕ → Ren) (J : ℕ → Finset CoordIdx) : Prop where
  disjoint2 : Disjoint I I₁
  aux65 : ∀ i, ExistsImpPerm (σ i) I₁ (J i)
  aux55 : ∀ i, Disjoint (J i) (I ∪ I₁)
  field101 : Pairwise fun i i' => Disjoint (J i) (J i')
theorem aux385 {I I₁ : Finset CoordIdx} (h : Disjoint I I₁) (I₀ : Finset CoordIdx) :
    ∃ σ J, DisjointUnionPairwise I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, aux65, aux55, field101⟩ := NSOneAndImp.existsImp_and_disjoint_union I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at aux55
  exact ⟨σ, J, ⟨h, aux65, fun i => Finset.disjoint_union_right.2 ⟨(aux55 i).2.1, (aux55 i).1⟩, field101⟩,
    fun i => (aux55 i).2.2⟩
private theorem smul_projAbs_eq_projAbs {g : Ren} {I : Finset CoordIdx} (hg : Renaming g.1 I) (u : X) :
    g • projAbsSupportedIn I u = projAbsSupportedIn I (g • u) :=
  smul_proj_eq_proj (isClosedConvex_abs_supportedIn I) (fun _ hy => SupportedIn.renaming hy hg)
    (fun _ hy => SupportedIn.renaming (g := g⁻¹) hy hg.inv2) u
private theorem projAbs_smul_eq_projAbs {g : Ren} {I I' : Finset CoordIdx} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    projAbsSupportedIn I (g • u) = projAbsSupportedIn I u := proj_smul_eq_proj (isClosedConvex_abs_supportedIn I) (fun _ hy => hy g I' hg hd) u
private theorem projAbs_union_eq_projAbs {I I₁ I₂ : Finset CoordIdx} {u : X} (hu : SupportedIn (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : projAbsSupportedIn (I ∪ I₂) u = projAbsSupportedIn I u := by
  have predPred : NSOneAndImp.RenI''Finset (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | SupportedIn (I ∪ J) y} = NSOneAndImp.absRenFinset X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [projAbsSupportedIn, projAbsSupportedIn, set, this, NSOneAndImp.proj_absRen_eq_proj smul_zero_eq_zero3 predPred hu off]
private theorem DisjointUnionPairwise.field16 {I I₁ σ J} (h : DisjointUnionPairwise I I₁ σ J) {u : X} (hu : SupportedIn (I ∪ I₁) u) :
    NSOneAndImp.Pred24 (fun i => σ i • u) (projAbsSupportedIn I u) := fun N i => by
  have aux55 := fun j => Finset.disjoint_union_right.1 (h.aux55 j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disjoint2, (aux55 j).1.symm⟩
  have h6 : ∀ j, SupportedIn (I ∪ J j) (σ j • u) := fun j => hu.aux65 (h.aux65 j) (off j)
  let Pred41 := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, isClosedConvex_abs_supportedIn (I ∪ Pred41), (zeroZero_abs_supportedIn_and _).1.smul, fun j hj hji => (h6 j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (projAbs_union_eq_projAbs (h6 i) (Finset.disjoint_union_right.2 ⟨(aux55 i).1, ?_⟩)).trans
    (projAbs_smul_eq_projAbs (h.aux65 i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.field101 (Finset.ne_of_mem_erase hj).symm
private theorem dist_geZero_pow_le {x : ℕ → X} {p : X} {r : ℝ} (h : NSOneAndImp.Pred24 x p) (hr : ∀ i, nrm (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (geZeroInv x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [geZero_add_one_eq, Nat.cast_succ]
  exact h.average hr n
theorem projAbs_eq_condProj {I I₁ : Finset CoordIdx} (hd : Disjoint I I₁) {Z : Omega → Γ} {Z₁ : Omega → Δ}
    (eqGt5 : DependsOn Z (I : Set CoordIdx)) (d4 : DependsOn Z₁ (I₁ : Set CoordIdx)) {u : X} (hu : DependsOnRV (paired Z Z₁) u) :
    projAbsSupportedIn I u = condProj Z u := by
  refine (proj_eq_proj (isClosedConvex3 Z) (isClosedConvex_abs_supportedIn I) (fun _ hy => DependsOnRV.supportedIn5 hy eqGt5) fun g hg => ?_).symm
  obtain ⟨J, tendstoAtTop⟩ := g.2
  obtain ⟨σ, I₁', aux55, hσ⟩ := disjoint_union_and_existsImp I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at aux55
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, aux55.2.1.symm⟩
  have one3 : DependsOn (permute σ Z₁) (I₁' : Set CoordIdx) := by
    simpa using hσ.dependsOn_permute_union_finset (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using d4)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [NSOneAndImp.permute_paired_eq_paired σ Z, NSOneAndImp.permute_paired_eq_paired g (permute σ Z), Renaming.permute_eq4 hσ.renaming.1 off.symm eqGt5, hg,
      Renaming.permute_eq4 tendstoAtTop aux55.2.2.symm one3])
  have h6 : SupportedIn (I ∪ I₁') (σ • u) := (hu.supportedIn5 (NSOneAndImp.dependsOn_paired_coordIdx_set_coordIdx eqGt5 d4)).aux65 hσ off
  have e : projAbsSupportedIn I u = projAbsSupportedIn (I ∪ J) (σ • u) := by
    rw [projAbs_union_eq_projAbs h6 (Finset.disjoint_union_right.2 aux55.2), projAbs_smul_eq_projAbs hσ.renaming.1 off]
  change g • projAbsSupportedIn I u = projAbsSupportedIn I u
  rw [e, smul_projAbs_eq_projAbs (tendstoAtTop.mono Finset.subset_union_right), fixed]
theorem projAbs_empty_eq_projAbs {I₁ : Finset CoordIdx} {u : X} (hu : SupportedIn I₁ u) : projAbsSupportedIn ∅ u = projAbsRenSmul u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem field138 {Z : Omega → Γ} {Z' : Omega → Δ} {E : Omega → Θ} (h : LocAndLoc Z Z' E) (hE : FactorsThru E Z) {u : X}
    (hu : DependsOnRV Z' u) : condProj Z u = condProj E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.permute_eq5 hE hI
  have d4 : DependsOnRV (paired E (coordsOn I₁)) (g • u) := (hu.smul g).mono fn
  have d5 : DependsOnRV (paired Z (coordsOn I₁)) (g • u) :=
    d4.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [smul_condProj_eq_condProj, smul_condProj_eq_condProj, keep, NSOneAndImp.permute_eq6 hE keep, ← projAbs_eq_condProj hd hI (NSOneAndImp.dependsOn_coordsOn_set_coordIdx I₁) d5,
    projAbs_eq_condProj hd (NSOneAndImp.dependsOn2 hE hI) (NSOneAndImp.dependsOn_coordsOn_set_coordIdx I₁) d4]
theorem condProj_eq_projAbs {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {u : X} (hu : DependsOnRV Z' u) : condProj Z u = projAbsRenSmul u :=
  (field138 (NSOneAndImp.locAnd_eq_gt h) (fun _ _ _ => rfl) hu).trans (condProj_eq_gt_eq () u)
theorem proj_abs_ren_finset {I I₀ : Finset CoordIdx} (hd : Disjoint I I₀) {Z : Omega → Γ} (eqGt5 : DependsOn Z (I : Set CoordIdx)) {u : X}
    (hu : SupportedIn I u) :
    proj {y : X | ∀ (g : Ren) (I' : Finset CoordIdx), permute g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      condProj Z u := by
  have predPred : NSOneAndImp.RenI''Finset (fun g _ => permute g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.permute_eq4 hσ hS.symm eqGt5
    change permute σ⁻¹ (permute g (permute σ Z)) = Z
    rw [keep, show permute g Z = permute σ Z from hg.trans keep.symm, NSOneAndImp.permute_inv_permute_eq]
  refine (NSOneAndImp.proj_absRen_eq_proj smul_zero_eq_zero3 predPred hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem supportedIn_condProj {I : Finset CoordIdx} {Z : Omega → Γ} (eqGt5 : DependsOn Z (I : Set CoordIdx)) (u : X) :
    SupportedIn I (condProj Z u) := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 u).1.supportedIn5 eqGt5
theorem dist_geZero_eq_gt_smul_projAbs_pow {I I₁ σ J} (h : DisjointUnionPairwise I I₁ σ J) {u : X} (hu : SupportedIn (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (geZeroInv (fun i => σ i • u) N) (projAbsSupportedIn I u) ^ 2 ≤ nrm u ^ 2 / N :=
  dist_geZero_pow_le (h.field16 hu) (fun i => (nrm_smul_eq_nrm (σ i) u).le) hN
structure KeepPermuteEq (Z : Omega → Γ) (f3 : ℕ → Omega → Δ) (g : ℕ → Ren) : Prop where
  keep : ∀ i, permute (g i) Z = Z
  move : ∀ i, permute (g i) (f3 0) = f3 i
  ind : ∀ i, Indep (f3 i) (paired Z fun ω (l : Fin i) => f3 l ω)
theorem zero_lt_imp_dist {Z : Omega → Γ} {f3 : ℕ → Omega → Δ} {g} (h : KeepPermuteEq Z f3 g) {u : X} (hu : DependsOnRV (paired Z (f3 0)) u) :
    (∀ N : ℕ, 0 < N → dist (geZeroInv (fun i => g i • u) N) (condProj Z u) ^ 2 ≤ nrm u ^ 2 / N) ∧
    Tendsto (inclOf fun i => g i • u) atTop (𝓝 (condProj Z u)) := by
  have field16 : NSOneAndImp.Pred24 (fun i => g i • u) (condProj Z u) := fun N i => by
    have fix : ∀ j, DependsOnRV (paired Z (f3 j)) (g j • u) := fun j => by
      simpa only [NSOneAndImp.permute_paired_eq_paired, h.keep, h.move] using hu.smul (g j)
    have fn : FactorsThru Z (NSOneAndImp.fn152 Z f3 i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, isClosedConvex3 (NSOneAndImp.fn152 Z f3 i (N + 1)), (zeroZero_abs_dependsOnRV_and _).1.smul,
      fun j hj hji => (fix j).mono (NSOneAndImp.factorsThru_paired2 (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (field138 (NSOneAndImp.locAnd_paired2 (NSOneAndImp.indep3 h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact proj_smul_eq_proj (isClosedConvex3 Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => dist_geZero_pow_le field16 (fun i => (nrm_smul_eq_nrm (g i) u).le) hN,
    field16.tendsto_eq_gt_structureEq fun i => (nrm_smul_eq_nrm (g i) u).le⟩
theorem sum_fin_imp_dist (S : Subgroup Ren) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (geZeroInv (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ nrm u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := zeroZero_abs_mem_smul (X := X) (S : Set Ren)
  have imp2 := dist_proj_le_dist (cone.1.isClosedConvex cone.2) u cone.1.zero
  simp only [geZero_add_one_eq, e]
  refine (sum_fin_add_one_imp_dist_absZero (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact imp2
theorem dist_proj_abs_ren {Z : Omega → Γ} (eqGt5 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset CoordIdx) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : Ren, permute g Z = Z → Renaming g.1 I' → g • y = y} u) (condProj Z u) ≤ ε := by
  have cc : ∀ I : Finset CoordIdx, IsClosedConvex {y : X | ∀ g : Ren, permute g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := zeroZero_abs_mem_smul (X := X) {g | permute g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.isClosedConvex cone.2
  have e : ⋂ I : Finset CoordIdx, {y : X | ∀ g : Ren, permute g Z = Z → Renaming g.1 I → g • y = y} = {y | DependsOnRV Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendsto_eq_gt_proj_atTop_proj cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (isClosedConvex3 Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end CoreLib.ModP
