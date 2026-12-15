import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldNumberFieldFintype

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace MvPolynomialFactPrime

def eqGt {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_eq_sum_div_not_mem {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (fn94 : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [fn94 l l.2, zero_mul]),
    zero_add]

theorem notMem_iff_not_mem_aeval {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    Not_memAevalEq T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (eqGt T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (eqGt T ρ x *ᵥ fun l => v l) i := by
    intro v fn94 i
    rw [sum_eq_sum_div_not_mem T v _ fn94]
    simp only [eqGt, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h h8 => ?_, fun h8 v fn94 hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h8
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have h9 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have fn94 : v = 0 := h v h9 fun i hi => by rw [key v h9 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun fn94 j)
  · have hw : (eqGt T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v fn94 i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra h10
      exact h8 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h10, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact fn94 l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aeval_subst_eq {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (NSAlgOfSize.NSAndJumpOne.subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add f g hf hg => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem subst_algebraMap_comp_eq_map_algebraMap_subst {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : NSAlgOfSize.NSAndJumpOne.subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (NSAlgOfSize.NSAndJumpOne.subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add f g hf hg => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_mem_and_aeval_eq_aeval {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : Arithmetic2.V.Def K F)
    (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have h8 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [Arithmetic2.V.Def.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← h8]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← h8]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, h8, e2]
  exact ⟨(ev P).2, rfl⟩

def topSubringSubtype (F : Type) [Field F] : Arithmetic2.V.Def F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem topSubring_eq {F : Type} [Field F] (f : F) : (topSubringSubtype F).val f = f := by
  unfold Arithmetic2.V.Def.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem closure_topSubring_set_eq (F : Type) [Field F] : Subfield.closure ((topSubringSubtype F).A : Set F) = ⊤ := by
  simp [topSubringSubtype]

theorem notMem_eq_gt_subst {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : Arithmetic2.V.Def K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (h6 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : Not_memAevalEq T (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x) :
    Not_memAevalEq T (fun i => NSAlgOfSize.NSAndJumpOne.subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [notMem_iff_not_mem_aeval] at hx ⊢
  refine ⟨fun i hi => by rw [aeval_subst_eq]; exact h6 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (NSAlgOfSize.NSAndJumpOne.subst c (ρ i))
  have hJ' : eqGt T (fun i => NSAlgOfSize.NSAndJumpOne.subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [eqGt, Q, subst_algebraMap_comp_eq_map_algebraMap_subst, pderiv_map, aeval_map_algebraMap]
  have tendstoAtTop : eqGt T
      (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [eqGt, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [tendstoAtTop, ← AlgHom.map_det, ← (aeval_mem_and_aeval_eq_aeval z x x' hc hx' Q.det).2, h]
  simp only [Arithmetic2.V.Def.val, zero_mem, dite_true]
  exact z.φ.map_zero

end MvPolynomialFactPrime

theorem fieldChar11 : FieldCharImpField := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (MvPolynomialFactPrime.topSubringSubtype F).val ∘ c = c :=
      funext fun k => MvPolynomialFactPrime.topSubring_eq (c k)
  obtain ⟨K, kappa3, h8, x', z, hloc, hconst, x2, h6, hind, -⟩ :=
    hlift F F γ ι (MvPolynomialFactPrime.topSubringSubtype F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (MvPolynomialFactPrime.closure_topSubring_set_eq F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [MvPolynomialFactPrime.topSubring_eq] using hconst f (Subring.mem_top _)
  have x3 := MvPolynomialFactPrime.notMem_eq_gt_subst z c ρ x x' hconst' x2 h6 hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have h9 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have h10 : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [h10] at h9
  exact ⟨K, kappa3, h8, x', z, hloc, hconst', x2, x3, h9⟩

end ExplicitBounds2.NS393.NSFieldAlgebraMv
