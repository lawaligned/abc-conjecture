module

public import Arithmetic.CoreLib.LatticeSystem.BotMemFintypeBot

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
set_option linter.unusedSectionVars false

namespace LatticeSystem
variable {R : Type} [CommRing R] {M N P : LatticeSystem.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem le_iff_le7 {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem one_eq_one3 (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem one_eq_one5 (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem top_sub_one_eq : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem bot_sub_one_eq : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem map_one_eq_one (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (actOn M.W t) := rfl
@[simp] theorem pullback_one_eq_one (t : Matrix κ ι R) (B : M.Sub κ) : (B.pullback t).1 = B.1.comap (actOn M.W t) := rfl
theorem mem_map_one_iff_exists_mem_one {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, actOn M.W t x = y := Iff.rfl
theorem mem_pullback_one_iff_actOn_mem_one {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.pullback t).1 ↔ actOn M.W t x ∈ B.1 := Iff.rfl
theorem mem_oplus_one_iff_eq_gt_inl {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.oplus B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_piProd_one_iff_eq_gt {A : J → M.Sub ι} {x} : x ∈ (Sub.piProd A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_one_iff_eq_gt_mem {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_along_one_iff_exists_eq {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.along v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [actOn_eq_sum_smul]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [actOn_eq_sum_smul]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem sup_one_eq_sup (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem inf_one_eq_inf (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem galoisConnection_map_eq_pullback (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.pullback t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem map_le_iff_le_pullback {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.pullback t :=
  galoisConnection_map_eq_pullback t A B
theorem map_le_map2 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (galoisConnection_map_eq_pullback t).monotone_l h
theorem aux293 (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.pullback t ≤ B.pullback t :=
  (galoisConnection_map_eq_pullback t).monotone_u h
theorem map3 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (galoisConnection_map_eq_pullback t).l_sup
theorem pullback_eq_pullback (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).pullback t = A.pullback t ⊓ B.pullback t :=
  (galoisConnection_map_eq_pullback t).u_inf
@[simp] theorem bot_sub_map_eq (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (galoisConnection_map_eq_pullback t).l_bot
@[simp] theorem top_sub_pullback_eq_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).pullback t = ⊤ := (galoisConnection_map_eq_pullback t).u_top
theorem map_eq_map_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [actOn_mul_eq_actOn, Submodule.map_comp]
theorem pullback_eq_pullback_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.pullback s).pullback t = C.pullback (s * t) :=
  Subtype.ext <| by simp [actOn_mul_eq_actOn, Submodule.comap_comp]
@[simp] theorem map_one_matrix_eq [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem pullback_one_matrix_eq [DecidableEq ι] (A : M.Sub ι) : A.pullback (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem map_zero_matrix_eq (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem pullback_zero_matrix_eq (B : M.Sub κ) : B.pullback (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem pullback_map_eq_map (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.pullback t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem pullback_map_eq (t : Matrix κ ι R) (B : M.Sub κ) : (B.pullback t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← pullback_map_eq_map, top_inf_eq]
theorem map_pullback_eq2 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).pullback t = A ⊔ (⊥ : M.Sub κ).pullback t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem map_eq_pullback [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.pullback s := by
  refine le_antisymm (map_le_iff_le_pullback.2 ?_) ?_
  · rw [pullback_eq_pullback_mul, h', pullback_one_matrix_eq]
  · intro y hy
    exact ⟨_, hy, by rw [actOn_eq_actOn_mul, h, actOn_one_matrix_eq2]⟩
theorem mem_pullback_selMat_one {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.pullback (selMat R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_pullback_one_iff_actOn_mem_one, actOn_selMat_eq_comp]
theorem mem_map_selMat_one {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (selMat R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_map_one_iff_exists_mem_one, actOn_selMat_eq_comp]
theorem oplus_eq_pullback_selMat (A : M.Sub ι) (B : M.Sub κ) : A.oplus B = A.pullback (selMat R Sum.inl) ⊓ B.pullback (selMat R Sum.inr) :=
  Sub.ext fun _ => mem_oplus_one_iff_eq_gt_inl.trans (and_congr mem_pullback_selMat_one.symm mem_pullback_selMat_one.symm)
theorem piProd_eq_inf_eq (A : J → M.Sub ι) : Sub.piProd A = Finset.univ.inf fun j => (A j).pullback (selMat R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [mem_piProd_one_iff_eq_gt, inf_one_eq_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_pullback_selMat_one]
    rfl
theorem pow_eq_eq (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.pullback (selMat R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [mem_one_iff_eq_gt_mem, inf_one_eq_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_pullback_selMat_one]
    rfl
theorem oplus_le_oplus {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.oplus B ≤ A'.oplus B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem piProd_le_piProd {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.piProd A ≤ Sub.piProd B :=
  fun _ hx => mem_piProd_one_iff_eq_gt.2 fun j => h j (mem_piProd_one_iff_eq_gt.1 hx j)
theorem pow_le_pow6 {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => mem_one_iff_eq_gt_mem.2 fun j => h (mem_one_iff_eq_gt_mem.1 hx j)
theorem along_along (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.along v ≤ V.along v := map_le_map2 _ h
@[simp] theorem top_sub_oplus_top : (⊤ : M.Sub ι).oplus (⊤ : M.Sub κ) = ⊤ := by simp [oplus_eq_pullback_selMat]
@[simp] theorem piProd_eq_gt_top : Sub.piProd (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => mem_piProd_one_iff_eq_gt.2 fun _ => trivial
@[simp] theorem pow_top_sub_unit_eq_top : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => mem_one_iff_eq_gt_mem.2 fun _ => trivial
@[simp] theorem bot_sub_oplus_bot : (⊥ : M.Sub ι).oplus (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem piProd_eq_gt_bot : Sub.piProd (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from mem_piProd_one_iff_eq_gt.1 hx p.2) p.1
@[simp] theorem bot_sub_unit_pow : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from mem_one_iff_eq_gt_mem.1 hx i) ()
theorem oplus_eq_oplus2 (A A' : M.Sub ι) (B B' : M.Sub κ) : A.oplus B ⊓ A'.oplus B' = (A ⊓ A').oplus (B ⊓ B') := by
  simp only [oplus_eq_pullback_selMat, pullback_eq_pullback]; ac_rfl
theorem piProd_eq_gt_eq_piProd (A B : J → M.Sub ι) : (Sub.piProd fun j => A j ⊓ B j) = Sub.piProd A ⊓ Sub.piProd B :=
  Sub.ext fun x => by simp only [one_eq_one3, Submodule.mem_inf, mem_piProd_one_iff_eq_gt, forall_and]
theorem pow_eq_pow3 (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [one_eq_one3, Submodule.mem_inf, mem_one_iff_eq_gt_mem, forall_and]
theorem piProd_eq_gt_eq (A B : J → M.Sub ι) : (Sub.piProd fun j => A j ⊔ B j) = Sub.piProd A ⊔ Sub.piProd B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (piProd_le_piProd fun _ => le_sup_left) (piProd_le_piProd fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_piProd_one_iff_eq_gt.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_piProd_one_iff_eq_gt.2 ha, fun p => b p.2 p.1, mem_piProd_one_iff_eq_gt.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem pow_eq_pow2 (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pow_le_pow6 le_sup_left) (pow_le_pow6 le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_one_iff_eq_gt_mem.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), mem_one_iff_eq_gt_mem.2 ha, fun i => b i (), mem_one_iff_eq_gt_mem.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem oplus_eq_oplus (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').oplus (B ⊔ B') = A.oplus B ⊔ A'.oplus B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (oplus_le_oplus le_sup_left le_sup_left) (oplus_le_oplus le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem along_map_eq_along (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.along v).map t = U.along (t.mulVec v) := by
  rw [along, map_eq_map_mul]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def fn177 (M : LatticeSystem.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  fintypeMatrix2 t A := by simp only [BoundedLatticeHom.comp_apply, φ.fintypeMatrix2, ψ.fintypeMatrix2]
  fintypeMatrix3 t A := by simp only [BoundedLatticeHom.comp_apply, φ.fintypeMatrix3, ψ.fintypeMatrix3]
@[simp] theorem app_eq2 (A : M.Sub ι) : (Hom.fn177 M).app ι A = A := rfl
@[simp] theorem comp_app_eq_app (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem app_eq_app (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem appEqApp2 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem app_top_eq_top : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem appBotEqBot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem app_sup_eq_sup (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem app_inf_eq_inf (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem app_oplus_eq_app_oplus_app (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.oplus B) = (φ.app ι A).oplus (φ.app κ B) := by
  simp only [Sub.oplus_eq_pullback_selMat, app_eq_app, φ.fintypeMatrix3]
theorem app_piProd_eq_piProd_eq_gt_app (A : J → M.Sub ι) : φ.app _ (Sub.piProd A) = Sub.piProd fun j => φ.app ι (A j) := by
  simp only [Sub.piProd_eq_inf_eq, map_finset_inf, Function.comp_def, φ.fintypeMatrix3]
theorem app_pow_eq_app (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.pow_eq_eq, map_finset_inf, Function.comp_def, φ.fintypeMatrix3]
theorem app_along_eq_app (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.along v) = (φ.app Unit U).along v := φ.fintypeMatrix2 _ U
theorem fn212 {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, Struct70 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : Struct70 𝒰 ι A) : Struct70 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [appBotEqBot]; exact .bot _
  | inf _ _ a b => rw [app_eq_app]; exact a.inf b
  | sup _ _ a b => rw [appEqApp2]; exact a.sup b
  | map t _ a => rw [φ.fintypeMatrix2]; exact a.map t
  | comap t _ a => rw [φ.fintypeMatrix3]; exact a.comap t
theorem app_eq_app6 {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : Struct70 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [appBotEqBot, appBotEqBot]
  | inf _ _ a b => rw [app_eq_app, app_eq_app, a, b]
  | sup _ _ a b => rw [appEqApp2, appEqApp2, a, b]
  | map t _ a => rw [φ.fintypeMatrix2, ψ.fintypeMatrix2, a]
  | comap t _ a => rw [φ.fintypeMatrix3, ψ.fintypeMatrix3, a]
end Hom

namespace Struct70
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : Struct70 𝒰 ι ⊤ := by
  simpa using (Struct70.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem sup2 (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Struct70 𝒰 ι (A j)) : Struct70 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem struct_inf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Struct70 𝒰 ι (A j)) : Struct70 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem oplus {A : M.Sub ι} {B : M.Sub κ} (a : Struct70 𝒰 ι A) (b : Struct70 𝒰 κ B) : Struct70 𝒰 _ (A.oplus B) := by
  rw [Sub.oplus_eq_pullback_selMat]; exact (a.comap _).inf (b.comap _)
theorem piProd {A : J → M.Sub ι} (h : ∀ j, Struct70 𝒰 ι (A j)) : Struct70 𝒰 _ (Sub.piProd A) := by
  rw [Sub.piProd_eq_inf_eq]; exact struct_inf _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, Struct70 𝒱 Unit U) {A : M.Sub ι} (hA : Struct70 𝒰 ι A) : Struct70 𝒱 ι A :=
  (Hom.fn177 M).fn212 h hA
end Struct70

namespace SysAction
variable {G : Type} [Group G] (a : SysAction G M)
@[simp] theorem app_inv_app_eq (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem app_inv_eq (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def eqAppInvFun (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.app_inv_app_eq g
  right_inv := a.app_inv_eq g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem eqApp_eq_app (g : G) (A : M.Sub ι) : a.eqAppInvFun g ι A = (a.hom g).app ι A := rfl
def pullback {H : Type} [Group H] (f : H →* G) : SysAction H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end SysAction
end LatticeSystem

end CoreLib
