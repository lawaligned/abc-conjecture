module

public import Arithmetic.CoreLib.FinSystem.AppEqOneMapSupEq
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.FinSystem
open MetricCone
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FinSystem.{u} R} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) {ι : Type} [Fintype ι]

theorem spread_eq_sub_app_eq_spread (h : ∀ A : M.Sub ι, dimOf (M := N) (φ.app ι A) = dimOf A) (A B : M.Sub ι) :
    ModularVal.spread (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ModularVal.spread A B := by
  change dimOf (M := N) (φ.app ι A ⊔ φ.app ι B) - dimOf (M := N) (φ.app ι A ⊓ φ.app ι B) = dimOf (A ⊔ B) - dimOf (A ⊓ B)
  rw [← φ.appEqApp2, ← φ.app_eq_app, h, h]

theorem injective_app (h : ∀ A : M.Sub ι, dimOf (M := N) (φ.app ι A) = dimOf A) : Function.Injective (φ.app ι) :=
  fun A B e => ModularVal.eq345 (L := M.Sub ι) (by rw [← spread_eq_sub_app_eq_spread φ h, e, ModularVal.spread_eq_zero])

theorem app_iSup_sub_eq {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_sup_eq_sup _ A

theorem app_eq_app4 {ψ : M.toLatticeSystem.Hom N.toLatticeSystem} {𝒰 : Set (M.Sub Unit)} (hgen : M.exists2 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, dimOf (M := N) (φ.app ι A) = dimOf A) (hψ : ∀ A : M.Sub ι, dimOf (M := N) (ψ.app ι A) = dimOf A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine ModularVal.eq345 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ModularVal.zero_le_spread2 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have fn103 := ModularVal.le_add18 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [spread_eq_sub_app_eq_spread φ hφ, φ.app_eq_app6 h hB, spread_eq_sub_app_eq_spread ψ hψ, ModularVal.spread_eq_spread2 B] at fn103
  linarith

variable (h : ∀ A : M.Sub Unit, dimOf (M := N) (φ.app Unit A) = dimOf A)
theorem inner__eq_inner_15 (x y : M.F) : inner_ (fn101 φ h x) (fn101 φ h y) = inner_ x y := inner__eq_inner_7 (isometry4 φ h) (zero_eq_zero29 φ h) x y
theorem average_eq_average4 (x : M.F) : (fn101 φ h x).average = x.average := RFiltration.pushforward_average_eq_average _ _ _ x
theorem opposite_iff_opposite {x y : M.F} : RFiltration.Opposite (fn101 φ h x) (fn101 φ h y) ↔ RFiltration.Opposite x y := by
  rw [RFiltration.Opposite, RFiltration.Opposite, ← eq551, ← zero_eq_zero29 φ h, (isometry4 φ h).injective.eq_iff]
theorem pred82 {n n' x : M.F} (o : RFiltration.Opposite n n') (k : RFiltration.Pred64 n n' x) :
    RFiltration.Pred64 (fn101 φ h n) (fn101 φ h n') (fn101 φ h x) := by
  rw [((opposite_iff_opposite φ h).2 o).eq_pred_iff, inner__eq_inner_15, inner__eq_inner_15]
  exact (o.eq_pred_iff x).1 k

theorem eq143 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, fn101 φ h x = y := by
  choose s hs using hy
  have inj := injective_app φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.app_eq_app, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have subLe : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [eq_dimOf, h, one_mul, le_refl]
  have h6 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, eq_dimOf, eq_dimOf, h]
  have totalOf_eq : CoreLib.totalOf (M.Sub Unit) = CoreLib.totalOf (N.Sub Unit) := by
    rw [CoreLib.totalOf, CoreLib.totalOf, eq_dimOf, eq_dimOf, ← h, φ.app_top_eq_top]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, RFiltration.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', ValLattice.iInf_eq_iInf3 (L' := N.Sub Unit) mono subLe dir]
    simp only [hs]
  · rw [ValLattice.iSup_eq_iSup4 (L' := N.Sub Unit) mono subLe anti.directed_le, φ.app_top_eq_top]
    simp only [hs]
    exact y.top
  · rw [ValLattice.iInf_eq_iInf3 (L' := N.Sub Unit) mono subLe anti.directed_ge, φ.appBotEqBot]
    simp only [hs]
    exact y.bot
  · simpa only [h6] using y.integrableOnEqGtMulStep
  · simpa only [h6, totalOf_eq] using y.integrableOnEqGtMulTotalOf
end Isometric

section Gen
variable (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem dimOf_eq_appEq_app (A : (M.gen 𝒰).Sub ι) : dimOf (M := M) ((M.appEqOneMap_sup'Eq 𝒰).app ι A) = dimOf A := rfl
theorem mem_range_appEq_app {A : M.Sub ι} : A ∈ Set.range ((M.appEqOneMap_sup'Eq 𝒰).app ι) ↔ A ∈ M.exists2 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem mem_exists2 {A : M.Sub ι} (h : LatticeSystem.Struct70 𝒰 ι A) : A ∈ M.exists2 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [ModularVal.spread_eq_zero]⟩

variable {M 𝒰}
theorem struct_and_app_eq {N : FinSystem.{u} R} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : LatticeSystem.Struct70 𝒰 ι B) :
    ∃ A, LatticeSystem.Struct70 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.appBotEqBot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.app_eq_app A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.appEqApp2 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.fintypeMatrix2 t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.fintypeMatrix3 t A⟩

theorem gen_exists_eq_univ {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.appEqOneMap_sup'Eq 𝒰).app Unit V = U) :
    (M.gen 𝒰).exists2 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.mem_range_appEq_app 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := struct_and_app_eq (M.appEqOneMap_sup'Eq 𝒰) h hB
  exact ⟨B', hB', by rwa [spread_eq_sub_app_eq_spread _ (M.dimOf_eq_appEq_app 𝒰)] at d⟩
end Gen

end CoreLib.FinSystem
