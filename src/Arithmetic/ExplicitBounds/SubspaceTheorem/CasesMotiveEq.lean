import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def inrInlDef2 (g : FinImpFinAddOne N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) : FinSubOne2 N q d (kappa5 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def inverseWittVectorFbarPowKappa5 (M : ℤ) : WittVector p (ModP.Fbar p) := Ring.inverse ((M : WittVector p
    (ModP.Fbar p)) ^ kappa5 N t)

def casesMotiveEq (M : ℤ) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p
    (ModP.Fbar p)) :
    WittPt p (Fin (N + 1)) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) ×
      Fin d => kappa10 N q t + 1))
    (genPt p _ (ModP.Fbar p) (FinSubOne3.u g, i)) fun k =>
    ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) ×
        Fin d => kappa10 N q t + 1)
      (inverseWittVectorFbarPowKappa5 p N t M * a b) * genPt p _ (ModP.Fbar p) (FinSubOne3.y' g k b, i)

def mapFbarFin (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  WittPt.map (ev (ModP.Fbar p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (casesMotiveEq p N q d t M i g
      a)).toRingHom
    (WittPt.map (ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1)
        (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i g.1)))

def sumMapFbar4 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOne2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne2 N q d
      (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (mapInvDef p N q d σ B i g.1 j k * inverseWittVectorFbarPowKappa5 p N t M) *
    ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne2 N q d (kappa5 N t)
        × Fin d => kappa10 N q t + 1)
      (a b) * genPt p _ (ModP.Fbar p) (inrInlDef2 N q d t g k b, i)

def mapFbarKappa5 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : FinImpFinAddOne N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  WittPt.map (ev (ModP.Fbar p) (fun _ : FinSubOne2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))).toRingHom
    (sumMapFbar4 p N q d t σ B M i g a)
end

end ExplicitBounds2.SubspaceTheorem2
