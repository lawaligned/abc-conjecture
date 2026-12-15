import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def inrInlDefWittVectorFbar (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : FinSubOne N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def inverseWittVectorFbar (M : ℤ) : WittVector p (ModP.Fbar p) :=
  Ring.inverse ((M : WittVector p (ModP.Fbar p)) ^ mulAddOne8 N q t)

def sumMapFbar2 (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
        mulAddPowMul N q t + 1)
      (inverseWittVectorFbar p N q t M * a b) * genPt p _ (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i)

def mapFbarFin2 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) :=
  WittPt.map (ev (ModP.Fbar p) (fun _ : Fin N => mulAddPowMul N q t + 1) fun k =>
      genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t *
        sumMapFbar2 p N q d t M i g a k).toRingHom
    (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N (mapInvDefFactPrime p N q d σ B i g))

def sumMapFbarRingHomAlg (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOne N q d × Fin d => mulAddPowMul N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
      FinSubOne N q d × Fin d => mulAddPowMul N q t + 1)
      (mapInvDefFactPrime p N q d σ B i g j k * inverseWittVectorFbar p N q t M) *
    ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne N q d × Fin d =>
        mulAddPowMul N q t + 1)
      (a b) * genPt p _ (ModP.Fbar p) (inrInlDefWittVectorFbar N q d g k b, i)

def mapFbarFinEqGt (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) :=
  WittPt.map (ev (ModP.Fbar p) (fun _ : FinSubOne N q d × Fin d => mulAddPowMul N q t + 1)
      (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))).toRingHom
    (sumMapFbarRingHomAlg p N q d t σ B M i g a)
end

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
