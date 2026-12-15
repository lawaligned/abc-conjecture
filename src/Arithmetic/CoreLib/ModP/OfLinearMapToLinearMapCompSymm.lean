module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq15

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def inclOf (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def linearCombinationEqGtInclOfSingle (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => inclOf φ (f (single l 1))

theorem inclOf_add_eq_inclOf (a b : ℕ →₀ R) : inclOf φ (a + b) = inclOf φ a + inclOf φ b := by ext; simp [inclOf]
theorem inclOf_smul_eq_smul (c : R) (a : ℕ →₀ R) : inclOf φ (c • a) = φ c • inclOf φ a := by ext; simp [inclOf]
theorem inclOf_single_eq_single (l : ℕ) (c : R) : inclOf φ (single l c) = single l (φ c) := mapRange_single
theorem linearCombination_single_one_eq (f : Module.End R (ℕ →₀ R)) (l : ℕ) : linearCombinationEqGtInclOfSingle φ f (single l 1) = inclOf φ (f (single l 1)) := by
  simp [linearCombinationEqGtInclOfSingle]
theorem linearCombination_inclOf_eq_inclOf (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : linearCombinationEqGtInclOfSingle φ f (inclOf φ a) = inclOf φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [inclOf]
  | add a b ha hb => rw [inclOf_add_eq_inclOf, map_add, ha, hb, map_add, inclOf_add_eq_inclOf]
  | single l c =>
    rw [inclOf_single_eq_single, ← smul_single_one, map_smul, linearCombination_single_one_eq, ← smul_single_one l c, map_smul, inclOf_smul_eq_smul]
theorem linearCombination_one_eq_one : linearCombinationEqGtInclOfSingle φ 1 = 1 := by
  ext l : 2
  simp [linearCombination_single_one_eq, inclOf_single_eq_single]
theorem linearCombination_mul_eq_linearCombination (f f' : Module.End R (ℕ →₀ R)) : linearCombinationEqGtInclOfSingle φ (f * f') = linearCombinationEqGtInclOfSingle φ f * linearCombinationEqGtInclOfSingle φ f' := by
  ext l : 2
  simp [linearCombination_single_one_eq, linearCombination_inclOf_eq_inclOf]
theorem linearCombination_comp_linearCombination_eq {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    linearCombinationEqGtInclOfSingle φ f ∘ₗ linearCombinationEqGtInclOfSingle φ f' = LinearMap.id :=
  (linearCombination_mul_eq_linearCombination φ f f').symm.trans ((congrArg (linearCombinationEqGtInclOfSingle φ) h).trans (linearCombination_one_eq_one φ))
def ofLinearMapToLinearMapComp_symm (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (linearCombinationEqGtInclOfSingle φ g.toLinearMap) (linearCombinationEqGtInclOfSingle φ g.symm.toLinearMap)
    (linearCombination_comp_linearCombination_eq φ g.comp_symm) (linearCombination_comp_linearCombination_eq φ g.symm_comp)
theorem ofLinear_eq_linearCombination_toLinearMap (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : ofLinearMapToLinearMapComp_symm φ g a = linearCombinationEqGtInclOfSingle φ g.toLinearMap a := rfl

structure Imp where
  sec : K → R
  secZeroEq : sec 0 = 0
  secOneEq : sec 1 = 1
  secEq : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : Imp φ)
def Imp.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.secZeroEq
theorem Imp.inclOf_lift_eq (a : ℕ →₀ K) : inclOf φ (T.lift a) = a := by ext; simp [inclOf, Imp.lift, T.secEq]
theorem Imp.lift_single_one_eq (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [Imp.lift, T.secOneEq]
theorem Imp.lift_support_subset_support (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem Imp.aux477 {a : ℕ →₀ R} (h : inclOf φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [inclOf] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem Imp.isUnit5 {f : Module.End R (ℕ →₀ R)} (h : linearCombinationEqGtInclOfSingle φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.aux477 <| by
    have := linearCombination_inclOf_eq_inclOf φ f a
    rw [h] at this
    ext l
    simpa [inclOf, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem Imp.ofLinear_eq_and_single (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (fn94 : ∀ l, inclOf φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), ofLinearMapToLinearMapComp_symm φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : linearCombinationEqGtInclOfSingle φ f = h.toLinearMap := by
    ext l : 2
    simp [linearCombination_single_one_eq, f, fn94]
  have hf' : linearCombinationEqGtInclOfSingle φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [linearCombination_single_one_eq, f', T.inclOf_lift_eq]
  have right : IsUnit (f * f') := T.isUnit5 (by rw [linearCombination_mul_eq_linearCombination, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.isUnit5 (by rw [linearCombination_mul_eq_linearCombination, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem atTop_single_one_eq {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have fn94 : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span fn94).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span fn94 l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end CoreLib.ModP.NSEq15
