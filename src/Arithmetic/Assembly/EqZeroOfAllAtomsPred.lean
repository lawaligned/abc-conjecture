import Arithmetic.Assembly.FactPrimeFintype

open scoped BigOperators NNReal
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.LatticeSystem MvPolynomial
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (Fpbar Struct20 Struct39 one11 fn216)
open CoreLib.JetTheory.Jet (Mon VarT Alg TruncJets TruncDual annih weightEqGt restrictSupportAbsWeightEqLeDef fn100 SurjLeImp wtLT vanishAt indWt intPt)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem weightEq_eq_sum_mul_weightEq [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : Mon dep) :
    weightEqGt p ω a = ∑ l, ω l * weightEqGt p (indWt {l}) a := by
  simp only [weightEqGt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [indWt, Ne.symm hl]) (by simp)]
  simp only [indWt, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem zero_le_weightEq_one (a : Mon dep) : 0 ≤ weightEqGt p 1 a := by
  simp only [weightEqGt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem zero_lt_weightEq_one [Fact p.Prime] {a : Mon dep} (ha : a ≠ 0) : 0 < weightEqGt p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [weightEqGt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem mul_mem_dep_one {K : Type} [CommRing K] {N : ℝ} (φ : Alg K dep) {g : Alg K dep}
    (hg : g ∈ fn100 p dep K 1 N) : φ * g ∈ fn100 p dep K 1 N := by
  have hs : IsUpperSet {a : Mon dep | N ≤ weightEqGt p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ weightEqGt p 1 (a + c)
    simp only [weightEqGt, map_add]
    exact (show N ≤ weightEqGt p 1 a from ha).trans (le_add_of_nonneg_right (zero_le_weightEq_one c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem mem_dep_one [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : Alg K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ fn100 p dep K 1 N) : g ∈ fn100 p dep K 1 N := by
  classical
  rw [fn100, mem_restrictSupport_iff] at h ⊢
  by_contra h6
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 h6
  obtain ⟨c, hc, h11⟩ := (g.support.filter fun a => weightEqGt p 1 a < N).exists_min_image (weightEqGt p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, x2⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 x2)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have h14 : weightEqGt p 1 (x + y) = weightEqGt p 1 x + weightEqGt p 1 y := map_add (Finsupp.weight _) x y
      have hlt : weightEqGt p 1 y < weightEqGt p 1 c := by
        rw [← hxy]
        change weightEqGt p 1 y < weightEqGt p 1 (x + y)
        linarith [zero_lt_weightEq_one (p := p) hx]
      exact absurd (h11 y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans x2⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem sumOne_eq_sum_mul (ω : ι → ℝ) (t : VarT dep → ℕ) :
    sumOneMul p ω t = ∑ l, ω l * ∑ β ∈ fn216 dep {l}, divPowOne p t β := by
  simp only [sumOneMul, fn216, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : VarT dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem weightEq_eq_sumOne {a : Mon dep} {t : VarT dep → ℕ}
    (h : ∀ l, weightEqGt p (indWt {l}) a = ∑ β ∈ fn216 dep {l}, divPowOne p t β) (ω : ι → ℝ) :
    weightEqGt p ω a = sumOneMul p ω t := by
  rw [weightEq_eq_sum_mul_weightEq, sumOne_eq_sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem sumOne_indWt_eq_sum_mem_dep_divPow (T : Finset ι) (t : VarT dep → ℕ) :
    sumOneMul p (indWt T) t = ∑ β ∈ fn216 dep T, divPowOne p t β := by
  simp [sumOneMul, fn216, indWt, Finset.sum_filter]
end Degrees

section Struct54
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : FinSystemZeroFpbarVarTDep p dep} {h : ℕ}

private def fn194 (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W) (v : Z.N.toLatticeSystem.W) :
    Alg (Fpbar p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' => f (g.1 v)) (by simp) ρ.π)

private theorem coeff_eq_one (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W)
    (v : Z.N.toLatticeSystem.W) (a : Mon dep) : (fn194 ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem add_eq_add16 (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W)
    (v w : Z.N.toLatticeSystem.W) :
    fn194 ρ f (v + w) = fn194 ρ f v + fn194 ρ f w := by
  ext a
  simp [coeff_eq_one]

private theorem smul_eq_mul7 (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W) (c : Fpbar p)
    (v : Z.N.toLatticeSystem.W) : fn194 ρ f (c • v) = C c * fn194 ρ f v := by
  ext a
  simp [coeff_eq_one, coeff_C_mul]

private theorem one_sub_mul_mem (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W)
    (v : Z.N.toLatticeSystem.W) {N : ℝ} (hN : N ≤ h) (β : VarT dep) :
    fn194 ρ f ((Z.ϱ (X β)).1 v) - X β * fn194 ρ f v ∈ fn100 p dep (Fpbar p) 1 N := by
  classical
  rw [fn100, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, coeff_eq_one, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, coeff_eq_one]

private theorem one_sub_mul_mem_dep_fpbar_one (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W) {N : ℝ}
    (hN : N ≤ h) (φ : Alg (Fpbar p) dep) :
    ∀ v, fn194 ρ f ((Z.ϱ φ).1 v) - φ * fn194 ρ f v ∈ fn100 p dep (Fpbar p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (Fpbar p) Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (Fpbar p) Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' c).1 v = c • v from rfl, smul_eq_mul7,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, add_eq_add16]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (mul_mem_dep_one φ (one_sub_mul_mem ρ f v hN β))
      using 1
    ring

private theorem one_eq_mul {π : ∀ N : ℝ, Alg (Fpbar p) dep →ₗ[Fpbar p] TruncDual p dep (Fpbar p) N}
    {E : (ι → ℤ) → Alg (Fpbar p) dep} (hd : SurjLeImp p dep (Fpbar p) π E) (ρ : Z.Struct54 h)
    (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W) {N : ℝ} (hN : N ≤ h) (h8 : N ≤ p) (φ : Alg (Fpbar p) dep)
    (v : Z.N.toLatticeSystem.W) : π N (fn194 ρ f ((Z.ϱ φ).1 v)) = π N (φ * fn194 ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N h8]
  exact one_sub_mul_mem_dep_fpbar_one ρ f hN φ v

private theorem mem_restrictSupport_fpbar (ρ : Z.Struct54 h) (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W)
    {s : Set (VarT dep → ℕ)} {x : Unit → Z.N.toLatticeSystem.W} (hx : x ∈ (Z.G.aux36 s).1) {Q : Set (Mon dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, weightEqGt p ω a = sumOneMul p ω t) → a ∈ Q) :
    fn194 ρ f (x ()) ∈ restrictSupport (Fpbar p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra h11
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.prOf s = 0 := by
    simp only [CoreLib.JetTheory.TransferProp.Eq6.prOf, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra h6
      exact h11 (hQ a t ht (weightEq_eq_sumOne (ρ.degree a t h6)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [coeff_eq_one]
  change f ((ρ.π a).1 ((Z.G.prOf s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem eq_zero79 {π : ∀ N : ℝ, Alg (Fpbar p) dep →ₗ[Fpbar p] TruncDual p dep (Fpbar p) N}
    {E : (ι → ℤ) → Alg (Fpbar p) dep} (hd : SurjLeImp p dep (Fpbar p) π E) (ρ : Z.Struct54 h)
    (f : Module.Dual (Fpbar p) Z.N.toLatticeSystem.W) {N : ℝ} (h8 : N ≤ p) {x : Unit → Z.N.toLatticeSystem.W}
    (hx : x ∈ (Z.G.aux36 {t | N ≤ sumOneMul p 1 t}).1) : π N (fn194 ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N h8]
  exact mem_restrictSupport_fpbar ρ f hx fun a t ht hat => by
    change N ≤ weightEqGt p 1 a
    rw [hat 1]
    exact ht
end Struct54

section CMFieldProperties
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, Alg (Fpbar p) dep →ₗ[Fpbar p] TruncDual p dep (Fpbar p) N} {E : (ι → ℤ) → Alg (Fpbar p) dep}

private theorem mul_eq_zero16 (hd : SurjLeImp p dep (Fpbar p) π E) {N : ℝ} (h8 : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : Alg (Fpbar p) dep} (hg : g ∈ restrictSupportAbsWeightEqLeDef p dep (Fpbar p) (indWt T) θ)
    {F : Alg (Fpbar p) dep}
    (hF : F ∈ TruncJets p dep (Fpbar p) N) (h9 : F ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      annih p dep (Fpbar p) N (vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt T) θ) := by
    rw [← hd.leImpFinset N h8 z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (Fpbar p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h9

private theorem eq_zero78 (hd : SurjLeImp p dep (Fpbar p) π E) {N : ℝ} (h8 : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : Alg (Fpbar p) dep} (hg : g ∈ fn100 p dep (Fpbar p) τ γ)
    {F : Alg (Fpbar p) dep}
    (hF : F ∈ TruncJets p dep (Fpbar p) N) (h11 : F ∈ wtLT p dep (Fpbar p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ annih p dep (Fpbar p) N (wtLT p dep (Fpbar p) τ γ) := by
    rw [← hd.field35 N h8 τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h11

omit [Fintype ι] in
private theorem absAtom_dep_le_wtLT_dep_fpbar_one (N N' : ℝ) (K : Term (Constraint ι (ι → ℤ))) :
    absAtomEqGtVanishAt p dep N N' K ≤ wtLT p dep (Fpbar p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ} {X : Struct20 p Ω (one11 dep) κ} {P : Struct39} {η : ℝ}
  {d4 : Dep X P η E} {h : ℕ}

private theorem eq_zero_of_allAtoms_pred (hd : SurjLeImp p dep (Fpbar p) π E) (ρ : d4.Struct54 h)
    (f : Module.Dual (Fpbar p) d4.N.toLatticeSystem.W) {e : ℝ} (h10 : (1 - e) * P.N ≤ h) (h8 : (1 - e) * P.N ≤ p)
    (hO : d4.L.lift (X.Alg P) ≤ d4.G.aux36 {t | (1 - e) * P.N ≤ sumOneMul p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → d4.L.lift (fn158 X P (.c ω γ)) ≤
      d4.G.aux36 {t | (γ - e) * P.N ≤ sumOneMul p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ sumOneMul p 1 t})
    (hT : ∀ T : Finset ι, ((fn216 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : Term (Constraint ι (ι → ℤ))) :
    K.AllAtoms Pred6 → ∀ x ∈ (K.eval d4.eqEq22).1, ∀ F (hF : F ∈ TruncJets p dep (Fpbar p) ((1 - e) * P.N)),
      F ∈ absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (K.map (fn51 e)) →
        π _ (fn194 ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF x2
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((d4.G.aux36 {t | ∑ β ∈ fn216 dep T, (divPowOne p t β - P.Δ + 6) ≤
        θ * P.N}).mapEnd (d4.ϱ (E z))).1 ⊔ (d4.L.lift (X.Alg P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have h11 : F ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt T) ((θ + e) * P.N) ⊓
        wtLT p dep (Fpbar p) 1 ((1 - e) * P.N) := x2
      have h9 := (Submodule.mem_inf.1 h11).1
      change π _ (fn194 ρ f ((d4.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [add_eq_add16, map_add, LinearMap.add_apply, eq_zero79 hd ρ f h8 (hO ho),
        LinearMap.zero_apply, add_zero, one_eq_mul hd ρ f h10 h8]
      refine mul_eq_zero16 hd h8 z T _ ?_ hF h9
      refine mem_restrictSupport_fpbar ρ f hw fun a t ht hat => ?_
      change weightEqGt p (indWt T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ fn216 dep T, (divPowOne p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, sumOne_indWt_eq_sum_mem_dep_divPow]
      have h14 := hT T
      rw [mul_sub] at h14
      rw [add_mul]
      linarith
    | c ω γ =>
      have h11 : F ∈ wtLT p dep (Fpbar p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        wtLT p dep (Fpbar p) 1 ((1 - e) * P.N) := x2
      have x3 := (Submodule.mem_inf.1 h11).1
      have hg := mem_restrictSupport_fpbar ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        weightEqGt p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ weightEqGt p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ weightEqGt p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ weightEqGt p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have h15 : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ h8]
        exact hg'
      rw [← hgg, map_add, h15, add_zero]
      exact eq_zero78 hd h8 _ (fun l => (ω l).2) _ hg hF x3
  | sup x y ihx ihy =>
    intro hK v fn94 F hF x2
    have hv' : v ∈ (x.eval d4.eqEq22).1 ⊔ (y.eval d4.eqEq22).1 := fn94
    have h11 : F ∈ absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (x.map (fn51 e)) ⊓
      absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (y.map (fn51 e)) := x2
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (fn194 ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [add_eq_add16, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 h11).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 h11).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v fn94 F hF x2
    have hv' : v ∈ (x.eval d4.eqEq22).1 ⊓ (y.eval d4.eqEq22).1 := fn94
    have h11 : F ∈ absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (x.map (fn51 e)) ⊔
      absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (y.map (fn51 e)) := x2
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 h11
    have h₁ := absAtom_dep_le_wtLT_dep_fpbar_one _ _ _ hF₁
    have h₂ := absAtom_dep_le_wtLT_dep_fpbar_one _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : TruncJets p dep (Fpbar p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end CMFieldProperties

theorem structImp5 : StructImpImpFactPrime4 := by
  intro scale field35 p _ ι _ _ dep n a e σ S ρ z K U hK x2 hU hUK c hc
  obtain ⟨h80, x3, h2, x4, -, -, x5, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, x6⟩ := field35 p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := fn110 (Fintype.card (VarT dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (VarT dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.field32
  have h11 : (1 : ℝ) ≤ Fintype.card (VarT dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have h14 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le h14
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have h8 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have h10 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((fn216 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((fn216 dep T).card : ℝ) ≤ Fintype.card (VarT dep) := by
      exact_mod_cast Finset.card_le_univ _
    have h15 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard h15, (fn216 dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.mem_one_of_le_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.mem_bot_sub_one_iff_eq_zero]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (Fpbar p)]
  intro f
  have key : fn194 ρ f (x ()) ∈ fn100 p dep (Fpbar p) 1 ((1 - e) * P.N) := by
    refine mem_dep_one (hd.constantCoeffEqOne z) ?_
    rw [← hd.ker _ h8, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ absAtomEqGtVanishAt p dep P.N ((1 - e) * P.N) (K.map (fn51 e)) ⊔
      (vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt Finset.univ) (2 * e * P.N) ⊓
        wtLT p dep (Fpbar p) 1 ((1 - e) * P.N)) := x2 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := absAtom_dep_le_wtLT_dep_fpbar_one _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : TruncJets p dep (Fpbar p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : fn194 ρ f (x ()) ∈ restrictSupportAbsWeightEqLeDef p dep (Fpbar p) (indWt Finset.univ) (2 * e * P.N) :=
      mem_restrictSupport_fpbar ρ f (hU hx) fun a t ht hat => by
        change weightEqGt p (indWt Finset.univ) a ≤ 2 * e * P.N
        have h1 : indWt (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indWt]
        rw [hat, h1]
        exact ht
    rw [mul_eq_zero16 hd h8 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← one_eq_mul hd ρ f h10 h8]
    exact eq_zero_of_allAtoms_pred hd ρ f h10 h8 hO x6 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra h6
  exact not_le.2 hc (((mem_restrictSupport_iff (Fpbar p)).1 key)
    (mem_support_iff.2 (by rwa [coeff_eq_one])))

end Arithmetic2.Assembly
