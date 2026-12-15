module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap
public import Arithmetic.CoreLib.NSFn.UnivEqGt

@[expose] public section

open Matrix
noncomputable section
namespace CoreLib.NSFn

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def univEqGt (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (actOn W k)).map (actOn W p)

variable {U}

theorem mem_univEq_iff_exists {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ univEqGt U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ actOn W k y = 0 ∧ actOn W p y = x := by
  simp only [univEqGt, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem actOn_fromRows_eq_zero {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    actOn W (fromRows k k') y = 0 ↔ actOn W k y = 0 ∧ actOn W k' y = 0 := by
  simp only [actOn_fromRows_eq_elim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem actOn_fromBlocks_zero_eq {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    actOn W (fromBlocks k 0 0 k') y = 0 ↔ actOn W k (fun j => y (.inl j)) = 0 ∧ actOn W k' (fun j => y (.inr j)) = 0 := by
  simp only [actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem mem_univEq_elim_iff {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ univEqGt U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      actOn W k (Sum.elim y z) = 0 ∧ actOn W p (Sum.elim y z) = x := by
  rw [mem_univEq_iff_exists]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem univEq_zero_matrix_eq (a : ν → T) (k : Matrix μ ν R) : univEqGt U a k (0 : Matrix ι ν R) = ⊥ := by simp [univEqGt]

theorem univEq_map_actOn_eq [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (univEqGt U a k p).map (actOn W t) = univEqGt U a k (t * p) := by
  rw [univEqGt, univEqGt, actOn_mul_eq_actOn, Submodule.map_comp]

theorem univEq_bot_submodule_imp [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    univEqGt U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (actOn W t) = univEqGt U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, mem_univEq_iff_exists, actOn_fromRows_eq_zero, actOn_mul_eq_actOn2]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem univEq_eq_univEq_elim (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    univEqGt U a k p ⊔ univEqGt U a' k' p' = univEqGt U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, mem_univEq_elim_iff, actOn_fromBlocks_zero_eq, actOn_fromCols_eq_actOn, Sum.elim_inl, Sum.elim_inr]
  simp only [mem_univEq_iff_exists]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem univEq_eq_univEq_elim_fromRows_fromBlocks_zero (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : univEqGt U a k p ⊓ univEqGt U a' k' p' =
      univEqGt U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, mem_univEq_elim_iff, actOn_fromRows_eq_zero, actOn_fromBlocks_zero_eq, actOn_fromCols_eq_actOn, Sum.elim_inl,
    Sum.elim_inr, actOn_sub_eq_sub_actOn, actOn_zero_eq_zero, add_zero, add_neg_eq_zero]
  simp only [mem_univEq_iff_exists]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem univEq_comap_actOn_eq [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (univEqGt U a k p).comap (actOn W t) =
      univEqGt U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, mem_univEq_elim_iff, actOn_fromRows_eq_zero, actOn_fromCols_eq_actOn, Sum.elim_inl,
    Sum.elim_inr, actOn_sub_eq_sub_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [mem_univEq_iff_exists]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure FintypeImpMatrix2 (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [arg34 : Fintype ν]
  [arg20 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FintypeImpMatrix2.arg34 FintypeImpMatrix2.arg20

variable (U) in
def FintypeImpMatrix2.val (w : FintypeImpMatrix2 R T ι) : Submodule R (ι → W) := univEqGt U w.a w.k w.p

theorem botMem_eq_gt_range {t₀ : T} (h₀ : U t₀ = ⊤) : Bot_memFintypeBot R W fun ι => Set.range (FintypeImpMatrix2.val U : FintypeImpMatrix2 R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, univEq_zero_matrix_eq _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (univEq_eq_univEq_elim_fromRows_fromBlocks_zero w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (univEq_eq_univEq_elim w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (univEq_map_actOn_eq w.a w.k w.p t).symm⟩
  fintypeMatrixMemImpComap := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (univEq_comap_actOn_eq h₀ w.a w.k w.p t).symm⟩

theorem univEq_zero_matrix_empty (a : ν → T) (t : Matrix κ ν R) : univEqGt U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := mem_univEq_iff_exists.1 hx
    have : actOn W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [actOn_eq_sum_smul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_univEq_iff_exists.2 ⟨Pi.single i u, fun j => ?_, actOn_zero_eq_zero _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [actOn_eq_sum_smul, Pi.single_apply]

end CoreLib.NSFn
