module
public import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq13
open MvPolynomial NSAux32

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def fn45 (u : VarT dep) : Set (VarT dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def subMul (u : VarT dep) : Alg (Alg K dep) dep := field42 p dep K (X u) - C (X u) - X u

theorem mvPolynomial_mem_supported2 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

theorem subMul_mem (u : VarT dep) (A : Subring (Alg (Alg K dep) dep))
    (hw : ∀ t ∈ fn45 u, C (X t) ∈ A) (he : ∀ t ∈ fn45 u, X t ∈ A) : subMul p K u ∈ A := by
  have h := add_coeff_sub_coeff (a := WittVector.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K u.1.1))
    (b := genPt p dep (Alg K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, genPt_one_coeff_one_eq, genPt_one_coeff_one_eq, ← field_dep_eq_map] at h
  · rw [WittVector.map_coeff, genPt_dep_coeff_eq (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [genPt_dep_coeff_eq (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

theorem subMul_coeff_single_one {u v : VarT dep} (fn94 : v ∉ fn45 u) :
    (subMul p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : subMul p K u ∈ supported (Alg K dep) (fn45 u) :=
    subMul_mem u (supported (Alg K dep) (fn45 u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mvPolynomial_mem_supported2 ht
  by_contra h0
  exact fn94 (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem subMul_coeff_mem_supported (u : VarT dep) (I : Mon dep) : (subMul p K u).coeff I ∈ supported K (fn45 u) := by
  obtain ⟨G, hG⟩ := subMul_mem (p := p) u
    (MvPolynomial.map (σ := VarT dep) (supported K (fn45 u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, mvPolynomial_mem_supported2 ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

theorem field_dep_coeff_single [DecidableEq ι] (u v : VarT dep) :
    (field42 p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (subMul p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : Mon dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [subMul, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end CoreLib.JetTheory.Jet.NSEq13
