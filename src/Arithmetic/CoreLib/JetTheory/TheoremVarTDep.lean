module
public import Arithmetic.CoreLib.JetTheory.Jet.Basic

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq13
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def theoremVarTDep (l : ι) (i : ℕ) (h : i < dep l) : VarT dep := ⟨(l, i), h⟩

theorem eq235 {u v : VarT dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem genPt_dep_coeff_eq {l : ι} {i : ℕ} (h : i < dep l) : (genPt p dep K l).coeff i = X (theoremVarTDep l i h) := by
  simp only [genPt, WittVector.coeff_mk, h, dite_true]
  rfl

theorem genPt_one_coeff_one_eq (v : VarT dep) : (genPt p dep K v.1.1).coeff v.1.2 = X v :=
  genPt_dep_coeff_eq v.2

variable [Fact p.Prime]

theorem field_dep_eq_map (v : VarT dep) :
    field42 p dep K (X v) =
      (WittVector.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K v.1.1) +
        genPt p dep (Alg K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_eq_truncate_iff_lt_coeff_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end CoreLib.JetTheory.Jet.NSEq13
