module

public import Arithmetic.CoreLib.ModP.DependsOnSetCoordIdxIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
variable {Γ Δ Θ : Type}

theorem isUniform_coordsOn (I : Finset CoordIdx) : IsUniform (coordsOn I) := by
  refine ⟨NSImpFinSize.loc_coordsOn I, fun c => ?_⟩
  rw [← NSImpFinSize.map_coordsOn_real_eq I c, map_measureReal_apply (NSImpFinSize.measurable_coordsOn I) MeasurableSet.of_discrete]
  rfl

theorem IsUniform.permute [Fintype Γ] {E : Omega → Γ} (h : IsUniform E) (g : Ren) : IsUniform (permute g E) :=
  ⟨h.1.permute g, fun c => (prOf_permute_eq_prOf g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem IsUniform.comp [Fintype Γ] [Fintype Δ] {E : Omega → Γ} (h : IsUniform E) {f : Γ → Δ} (hf : CardDivEq f) :
    IsUniform (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (NSImpFinSize.prOf_eq_gt_eq4 h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [ImpAbbrevAbbrevAux.prOf, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem cardDiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : CardDivEq e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem cardDiv2 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : CardDivEq f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace NSImpFinSize
theorem isUniform17 [Fintype Γ] [Fintype Δ] {E : Omega → Γ} (h : IsUniform E) (e : Γ ≃ Δ) : IsUniform fun ω => e (E ω) :=
  h.comp (cardDiv e)

theorem prOf_eq_gt_and_eq_prOf_eq {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    prOf (fun ω => P (Z ω) ∧ Q (Z' ω)) = prOf (fun ω => P (Z ω)) * prOf fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := mem39 h.1
  obtain ⟨t, ht⟩ := mem39 h.2.1
  rw [prOf_eq_gt_eq_prOf_eq (h.1.paired h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    prOf_eq_gt_eq_prOf_eq h.1 P hs, prOf_eq_gt_eq_prOf_eq h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact prOf_eq_prOf2 fun ω => Prod.ext_iff

theorem factorsThru3 (Z : Omega → Γ) : FactorsThru Z Z := fun _ _ e => e
theorem factorsThru_paired3 (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z (paired Z Z') := fun _ _ e => congrArg Prod.fst e
theorem factorsThru_paired (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z' (paired Z Z') := fun _ _ e => congrArg Prod.snd e

theorem isUniform19 [Fintype Γ] [Fintype Δ] {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) : IsUniform E := by
  refine ⟨h.1.aux405 (factorsThru_paired3 E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum_mem_prOf_eq_gt_eq_and (h.1.aux405 (factorsThru_paired E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (prOf_eq_prOf2 fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem isUniform18 [Fintype Γ] [Fintype Δ] {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) : IsUniform E' :=
  isUniform19 (isUniform17 h (Equiv.prodComm Γ Δ))
end NSImpFinSize

theorem isUniform_paired_iff_isUniform [Fintype Γ] [Fintype Δ] {E : Omega → Γ} {E' : Omega → Δ} :
    IsUniform (paired E E') ↔ IsUniform E ∧ IsUniform E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := NSImpFinSize.isUniform19 h
    have h₂ := NSImpFinSize.isUniform18 h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.paired h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => Prod.ext_iff

theorem isUniform_eq_gt_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, Omega → Γ α} : IsUniform (fun ω α => E α ω) ↔ (∀ α, IsUniform (E α)) ∧ LocAndPrOf E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, IsUniform (E α) := fun α => NSImpFinSize.isUniform19 (NSImpFinSize.isUniform17 h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.piProd h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => funext_iff

theorem Indep.symm {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact NSImpFinSize.prOf_eq_prOf2 fun ω => and_comm⟩

theorem Indep.permute {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') (g : Ren) : Indep (permute g Z) (permute g Z') := by
  refine ⟨h.1.permute g, h.2.1.permute g, fun c z => ?_⟩
  have e := prOf_permute_eq_prOf g ((h.1.paired h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := prOf_permute_eq_prOf g (h.1.comp (· = c))
  have e₂ := prOf_permute_eq_prOf g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : Omega → Γ} {Z' : Omega → Δ} {Y : Omega → Γ'} {Y' : Omega → Δ'} (h : Indep Z Z')
    (hY : FactorsThru Y Z) (hY' : FactorsThru Y' Z') : Indep Y Y' := by
  refine ⟨h.1.aux405 hY, h.2.1.aux405 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := NSImpFinSize.eq_gt_of_exists (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := NSImpFinSize.eq_gt_of_exists (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← NSImpFinSize.prOf_eq_gt_and_eq_prOf_eq h]
  exact NSImpFinSize.prOf_eq_prOf2 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep11 {Z : Omega → Γ} {Z' : Omega → Δ} {I I' : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx))
    (h' : DependsOn Z' (I' : Set CoordIdx)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => NSImpFinSize.prOf_eq_gt_and (NSImpFinSize.dependsOn h (NSImpFinSize.factorsThru Z (· = c)))
    (NSImpFinSize.dependsOn h' (NSImpFinSize.factorsThru Z' (· = z))) hd⟩

theorem Indep.eq520 {Z₁ : Omega → Γ} {Z₂ : Omega → Δ} {Z₃ : Omega → Θ} (h : Indep Z₁ (paired Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (paired Z₁ Z₂) Z₃ ∧ Indep Z₂ (paired Z₁ Z₃) := by
  have all : ∀ a b c, prOf (fun ω => Z₁ ω = a ∧ paired Z₂ Z₃ ω = (b, c)) =
      prOf (fun ω => Z₁ ω = a) * (prOf (fun ω => Z₂ ω = b) * prOf fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (NSImpFinSize.prOf_eq_prOf2 fun ω => Prod.ext_iff)
  have h₂ := h.mono (NSImpFinSize.factorsThru3 Z₁) (NSImpFinSize.factorsThru_paired3 Z₂ Z₃)
  have h₃ := h.mono (NSImpFinSize.factorsThru3 Z₁) (NSImpFinSize.factorsThru_paired Z₂ Z₃)
  refine ⟨⟨h.1.paired h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.paired h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => and_left_comm

theorem Indep.eq_gt [Fintype Γ] {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    IsUniform (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.paired h.2.1).comp fun x => e x.2 x.1
  have fn202 : ∀ c z, prOf (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * prOf fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact NSImpFinSize.prOf_eq_prOf2 fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have isUniform : IsUniform fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := NSImpFinSize.mem39 h.2.1
    rw [← NSImpFinSize.sum_mem_prOf_eq_gt_eq_and h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (NSImpFinSize.prOf_eq_prOf2 fun ω => and_comm).trans (fn202 c z),
      ← Finset.mul_sum, NSImpFinSize.sum_mem_prOf_eq_eq h.2.1 hs, mul_one]
  exact ⟨isUniform, loc, h.2.1, fun c z => by rw [fn202, isUniform.2]⟩

namespace NSImpFinSize
theorem locAnd2 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} {I : σ → Finset CoordIdx}
    (h : ∀ α, DependsOn (Z α) (I α : Set CoordIdx)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : LocAndPrOf Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, prOf (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, prOf fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using prOf_eq_one fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset CoordIdx) : Set CoordIdx) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← prOf_eq_gt_and (dependsOn (h α) (factorsThru _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact prOf_eq_prOf2 fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem eqGt_permute {Z : Omega → Γ} (h : Loc Z) (g : Ren) : EqGt (permute g Z) Z := fun c => prOf_permute_eq_prOf g (h.comp (· = c))

theorem eqGt32 [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : EqGt E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem eqGt_paired {Z Y : Omega → Γ} {Z' Y' : Omega → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : EqGt Z Y)
    (l' : EqGt Z' Y') : EqGt (paired Z Z') (paired Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end NSImpFinSize

end CoreLib.ModP
