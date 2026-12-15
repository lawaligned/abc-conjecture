module

public import Arithmetic.CoreLib.ActOnFromColsEqActOn

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.NSMemOneIff
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def fn216 (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem le_iff_le5 (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    fn216 j q S ≤ fn216 j q T ↔ S ≤ T := by
  rw [fn216, fn216, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem eq476 (hj : Function.Injective j) (S T : Submodule R Q) :
    fn216 j q (S ⊓ T) = fn216 j q S ⊓ fn216 j q T := by
  rw [fn216, Submodule.comap_inf, Submodule.map_inf _ hj, fn216, fn216]

theorem map_eq_map_bot (Z : Submodule R X) : fn216 j q (Z.map q) = Z.map j ⊔ fn216 j q ⊥ := by
  rw [fn216, Submodule.comap_map_eq, Submodule.map_sup, fn216, Submodule.comap_bot]

theorem eq435 (hq : Function.Surjective q) (S T : Submodule R Q) :
    fn216 j q (S ⊔ T) = fn216 j q S ⊔ fn216 j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, map_eq_map_bot, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem comap_map_eq_top (Z : Submodule R Y) : fn216 j q ((Z.comap j).map q) = Z ⊓ fn216 j q ⊤ ⊔ fn216 j q ⊥ := by
  rw [map_eq_map_bot, Submodule.map_comap_eq, inf_comm, fn216, fn216, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem map_eq_map11 (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : fn216 j' q' (S.map a) = (fn216 j q S).map c ⊔ fn216 j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, map_eq_map_bot, ← Submodule.map_comp, ← hcb, Submodule.map_comp, fn216, fn216]

theorem eq230 (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : fn216 j q (S.comap a) = (fn216 j' q' S).comap c ⊓ fn216 j q ⊤ := by
  have preimage : (S.comap a).comap q = ((fn216 j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, fn216,
      Submodule.comap_map_eq_of_injective hj']
  rw [fn216, preimage, Submodule.map_comap_eq, inf_comm, fn216, fn216, Submodule.comap_top, Submodule.map_top]
end Over

section FinMulTheorem
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def eqOneMap_add' (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_eqOne (A : Submodule R (κ → W)) : Function.Injective (eqOneMap_add' A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem surjective_compLeft {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem actOn_comp_compLeft_eq_compLeft_comp_actOn [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : actOn Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ actOn X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul]

open Classical in
theorem actOn_kroneckerMap_mul_one [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    actOn W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ eqOneMap_add' A ι = eqOneMap_add' A ι' ∘ₗ actOn A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [actOn_eq_sum_smul, eqOneMap_add', Fintype.sum_prod_type, Matrix.one_apply]

theorem actOn_eq [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => actOn (∀ i, V i) t x k i) = actOn (V i) t fun k => x k i := by
  funext k
  simp [actOn_eq_sum_smul]
end FinMulTheorem

end CoreLib.NSMemOneIff
