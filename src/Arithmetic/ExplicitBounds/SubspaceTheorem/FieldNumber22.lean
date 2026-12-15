import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix Function

namespace NSAffineHeightEq

variable {K : Type} [Field K] {n k m : ℕ}

def transFinCongrDef (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def elimTransFinSymm {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((transFinCongrDef h).symm i)

theorem elimTrans_transFin_inl_eq {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    elimTransFinSymm h f g (transFinCongrDef h (Sum.inl a)) = f a := by
  simp [elimTransFinSymm]

theorem elimTrans_transFin_inr_eq {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    elimTransFinSymm h f g (transFinCongrDef h (Sum.inr a)) = g a := by
  simp [elimTransFinSymm]

theorem elimTrans_update_eq_update {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    elimTransFinSymm h f (update g j x) = update (elimTransFinSymm h f g) (transFinCongrDef h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (transFinCongrDef h).surjective i
  rcases t with a | a
  · rw [elimTrans_transFin_inl_eq, update_of_ne (by simp), elimTrans_transFin_inl_eq]
  · rw [elimTrans_transFin_inr_eq]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), elimTrans_transFin_inr_eq]

theorem injective_elimTrans {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (elimTransFinSymm h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (transFinCongrDef h).surjective i
  obtain ⟨y, rfl⟩ := (transFinCongrDef h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [elimTrans_transFin_inl_eq, elimTrans_transFin_inr_eq] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem not_injective_elimTrans {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (elimTransFinSymm h f g) := fun hinj =>
  Sum.inl_ne_inr ((transFinCongrDef h).injective (hinj (by rw [elimTrans_transFin_inl_eq, elimTrans_transFin_inr_eq, hab])))

theorem comp_det_eq_zero (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, h6⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq h6 (by funext l; simp [hij])

theorem comp_det_ne_zero {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def detTheoremDecidableEq (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (elimTransFinSymm h w v)).det

theorem detTheorem_update_eq_updateRow [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    detTheoremDecidableEq h w (update v j x) =
      (updateRow (Matrix.of (elimTransFinSymm h w v)) (transFinCongrDef h (Sum.inr j)) x).det := by
  rw [detTheoremDecidableEq, elimTrans_update_eq_update]
  rfl

def eqDetTheoremMap_update_add' (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := detTheoremDecidableEq h w v
  map_update_add' v j x y := by
    rw [detTheorem_update_eq_updateRow, detTheorem_update_eq_updateRow, detTheorem_update_eq_updateRow, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [detTheorem_update_eq_updateRow, detTheorem_update_eq_updateRow, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j fn94 hij := by
    refine det_zero_of_row_eq (i := transFinCongrDef h (Sum.inr i)) (j := transFinCongrDef h (Sum.inr j))
      (by simpa using hij) ?_
    show elimTransFinSymm h w v _ = elimTransFinSymm h w v _
    rw [elimTrans_transFin_inr_eq, elimTrans_transFin_inr_eq, fn94]

theorem detTheorem_eq_gt_eq_gt_eq_comp (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    detTheoremDecidableEq h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ elimTransFinSymm h α β)).det := by
  unfold detTheoremDecidableEq
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (transFinCongrDef h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, elimTrans_transFin_inl_eq, elimTrans_transFin_inr_eq]

theorem detTheorem_eq_gt_eq (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    detTheoremDecidableEq h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [detTheorem_eq_gt_eq_gt_eq_comp]
  exact comp_det_eq_zero u (not_injective_elimTrans h a b hab)

theorem detTheorem_eq_gt_eq_gt_ne_zero (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : detTheoremDecidableEq h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [detTheorem_eq_gt_eq_gt_eq_comp]
  exact comp_det_ne_zero hu (injective_elimTrans h hα hβ hαβ)

theorem aux177 {s : ℕ} (I : Fin (n.choose s)) : Injective (fn207 n s I) := by
  unfold fn207
  exact (Finset.orderEmbOfFin _ _).injective

theorem range_eq_equivFin_symm_one {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (fn207 n s I) = ↑((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).1 := by
  unfold fn207
  exact Finset.range_orderEmbOfFin _ _

theorem eq252 {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, fn207 n s I c ∈ Set.range (fn207 n s J)) : I = J := by
  have hsub : ((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).1 ⊆ ((equivFinOfCardEqCard_finset_lenCard_fin n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (fn207 n s I) := by
      rw [range_eq_equivFin_symm_one]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [range_eq_equivFin_symm_one] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).2, ((equivFinOfCardEqCard_finset_lenCard_fin n s).symm J).2])
  exact (equivFinOfCardEqCard_finset_lenCard_fin n s).symm.injective (Subtype.ext heq)

theorem eq249 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = fn207 n m I (σ c) := by
  classical
  let S : finsetFinDiv n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (fn207 n m (equivFinOfCardEqCard_finset_lenCard_fin n m S)) = Set.range b := by
    rw [range_eq_equivFin_symm_one, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, fn207 n m (equivFinOfCardEqCard_finset_lenCard_fin n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (fn207 n m (equivFinOfCardEqCard_finset_lenCard_fin n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ h8 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← h8 c, ← h8 c', hcc])
  exact ⟨equivFinOfCardEqCard_finset_lenCard_fin n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (h8 c).symm⟩

theorem eq_gt_single_one (I : Fin (n.choose m)) :
    fn44 (fun c => (Pi.single (fn207 n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases tendstoAtTop : J = I
  · subst tendstoAtTop
    have h1 : (Matrix.of fun a b => (Pi.single (fn207 n m J b) (1 : K) : Fin n → K)
        (fn207 n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (aux177 J).eq_iff, hab, Ne.symm hab]
    simp only [fn44, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne tendstoAtTop]
    obtain ⟨c, hc⟩ : ∃ c, fn207 n m I c ∉ Set.range (fn207 n m J) := by
      by_contra hcon
      push Not at hcon
      exact tendstoAtTop (eq252 hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def detTheoremEqGt (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => detTheoremDecidableEq h w fun a => Pi.single (fn207 n m J a) 1

def detRowAlternatingFinImp (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (fn207 n m I))

theorem detRow_eq (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    detRowAlternatingFinImp I v = fn44 v I := by
  rw [fn44, ← det_transpose]
  rfl

theorem sum_mem_eq_sum_mem {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem detTheorem_eq_detTheorem (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    detTheoremEqGt h w ⬝ᵥ fn44 v = detTheoremDecidableEq h w v := by
  classical
  have key : (∑ I, detTheoremEqGt h w I • detRowAlternatingFinImp I) = eqDetTheoremMap_update_add' h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := eq249 hb
    have fn94 : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (fn207 n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [fn94, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sum_mem_eq_sum_mem]
    simp only [AlternatingMap.smul_apply, detRow_eq, eq_gt_single_one, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have fn94 := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sum_mem_eq_sum_mem, AlternatingMap.smul_apply, detRow_eq, smul_eq_mul] at fn94
  exact fn94

def eqCard_complCard_fin (h : k + m = n) : finsetFinDiv n m ≃ finsetFinDiv n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def equivFinTransEqCard (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (equivFinOfCardEqCard_finset_lenCard_fin n m).symm.trans ((eqCard_complCard_fin h).trans (equivFinOfCardEqCard_finset_lenCard_fin n k))

theorem range_equivFin_eq_range (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (fn207 n k (equivFinTransEqCard h J)) = (Set.range (fn207 n m J))ᶜ := by
  rw [range_eq_equivFin_symm_one, range_eq_equivFin_symm_one]
  simp [equivFinTransEqCard, eqCard_complCard_fin]

theorem eq_one_or_eq (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ detTheoremEqGt h w J = ε * fn44 w (equivFinTransEqCard h J) := by
  classical
  have hdisj : ∀ a b, fn207 n k (equivFinTransEqCard h J) a ≠ fn207 n m J b := by
    intro a b hab
    have h1 : fn207 n k (equivFinTransEqCard h J) a ∈ (Set.range (fn207 n m J))ᶜ := by
      rw [← range_equivFin_eq_range h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (elimTransFinSymm h (fn207 n k (equivFinTransEqCard h J)) (fn207 n m J)) :=
    injective_elimTrans h (aux177 _) (aux177 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (elimTransFinSymm h w fun a => Pi.single (fn207 n m J a) 1)
  have h8 : (M.submatrix id τ).submatrix (transFinCongrDef h) (transFinCongrDef h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (fn207 n k (equivFinTransEqCard h J) b))
        (Matrix.of fun a b => w a (fn207 n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, elimTrans_transFin_inl_eq]
    · simp [M, τ, elimTrans_transFin_inl_eq, elimTrans_transFin_inr_eq]
    · simp [M, τ, elimTrans_transFin_inl_eq, elimTrans_transFin_inr_eq, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, elimTrans_transFin_inr_eq]
      · simp [M, τ, elimTrans_transFin_inr_eq, Pi.single_apply, (aux177 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have h9 : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = fn44 w (equivFinTransEqCard h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (transFinCongrDef h), h8, det_fromBlocks_zero₂₁,
      det_one, mul_one, fn44, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← h9, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem affineHeight2_eq_gt_mul {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affineHeight2 (fun i => ε i * x (c i)) = affineHeight2 x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm2 w (fun i => ε i * x (c i)) = infiniteNorm2 w x := by
    intro w
    unfold infiniteNorm2
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm2 v (fun i => ε i * x (c i)) = finiteNorm2 v x := by
    intro v
    unfold finiteNorm2
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affineHeight2, relativeLogHeight2, h1, h2]

end Height

theorem filter_fin_eq_gt (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have h8 : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, h8, Nat.card_Ico]

theorem linearIndependent_finsetFin_eq_gt (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : finsetFinDiv n m => fn44 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => detTheoremEqGt h (fun a => u ((eqCard_complCard_fin h S).1.orderEmbOfFin
    (eqCard_complCard_fin h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, detTheorem_eq_detTheorem,
    smul_eq_mul] at hφ
  have h8 : ∀ x, x ∈ (eqCard_complCard_fin h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (detTheorem_eq_gt_eq_gt_ne_zero h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (h8 _).mp
      (Finset.orderEmbOfFin_mem (eqCard_complCard_fin h S).1 (eqCard_complCard_fin h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have h9 : t ∈ Set.range ((eqCard_complCard_fin h S).1.orderEmbOfFin (eqCard_complCard_fin h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((h8 t).mpr htS)
    have h10 : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := h9
    obtain ⟨b, hb⟩ := h10
    rw [detTheorem_eq_gt_eq h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end NSAffineHeightEq

open NSAffineHeightEq in
theorem fieldNumber8 : FieldNumberFieldLt := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : finsetFinDiv n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, filter_fin_eq_gt n k⟩, rfl⟩
  let P : Finset (finsetFinDiv n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ tendstoAtTop
      rw [tendstoAtTop, hJ₀, Finset.mem_filter] at hi
      omega
    · intro h6
      by_contra hcon
      push Not at hcon
      refine h6 (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have h8 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨detTheoremEqGt h (castLEAbbrevEq u k hk.le),
    fun c => fn44 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have h6 := detTheorem_eq_gt_eq_gt_ne_zero h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply h6
    have hd := detTheorem_eq_detTheorem h (castLEAbbrevEq u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using eq_one_or_eq h (castLEAbbrevEq u k hk.le)
    rw [show detTheoremEqGt h (castLEAbbrevEq u k hk.le) =
      fun J => ε J * fn44 (castLEAbbrevEq u k hk.le) (equivFinTransEqCard h J) from funext hξ]
    exact affineHeight2_eq_gt_mul (equivFinTransEqCard h) ε hε _
  ·
    exact (linearIndependent_finsetFin_eq_gt h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (detTheorem_eq_detTheorem h _ _).trans ?_
    obtain ⟨i, h9, hik⟩ := h8 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr h9
    obtain ⟨b, hb⟩ := hi
    exact detTheorem_eq_gt_eq h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, h8 c, rfl⟩

end ExplicitBounds2.SubspaceTheorem2
