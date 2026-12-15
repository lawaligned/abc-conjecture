module
public import Mathlib
public import Support.NSAux.MapRingHomActOnEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

def VarT {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (VarT dep) := Subtype.instDecidableEq

theorem finite_varT {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (VarT dep) :=
  Finite.of_injective (fun v : VarT dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, fn94⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (VarT dep) := @Fintype.ofFinite _ (finite_varT dep)

abbrev Alg (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (VarT dep) K

abbrev Mon {ι : Type} (dep : ι → ℕ) : Type := VarT dep →₀ ℕ

abbrev WittPt (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def varWt (v : VarT dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def wdeg (ω : ι → ℝ) (a : Mon dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * varWt p v) a

def pdeg [DecidableEq ι] (a : Mon dep) (l : ι) : ℕ := Finsupp.weight (fun v : VarT dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section Sec118
variable (K : Type) [CommRing K] (dep)

def wtLE (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | wdeg p ω a ≤ γ}
def wtLT (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | wdeg p ω a < γ}
def wtGE (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | γ ≤ wdeg p ω a}
def wtGT (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | γ < wdeg p ω a}
def wtEq (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | wdeg p ω a = γ}

abbrev TruncJets (T : ℝ) : Submodule K (Alg K dep) := wtLT p dep K 1 T

abbrev TruncDual (T : ℝ) : Type := Module.Dual K (TruncJets p dep K T)

def annih (T : ℝ) (N : Submodule K (Alg K dep)) : Submodule K (TruncDual p dep K T) :=
  (N.comap (TruncJets p dep K T).subtype).dualAnnihilator
end Sec118

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : WittPt p ι S) : Alg K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def WittPt.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : WittPt p ι S) : WittPt p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def genPt : WittPt p ι (Alg K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : VarT dep) else 0

variable (p dep) in
def field42 : Alg K dep →ₐ[K] Alg (Alg K dep) dep :=
  ev K dep (WittPt.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K) + genPt p dep (Alg K dep))

variable (p) in
def D (I : Mon dep) : Module.End K (Alg K dep) :=
  ((lcoeff (Alg K dep) I).restrictScalars K).comp (field42 p dep K).toLinearMap

variable (dep) in
def translate (y : WittPt p ι K) : Alg K dep →ₐ[K] Alg K dep :=
  ev K dep (WittPt.map (C : K →+* Alg K dep) y + genPt p dep K)

variable (dep) in
def vanishAt (y : WittPt p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (Alg K dep) :=
  (wtGT p dep K ω θ).comap (translate dep K y).toLinearMap

variable (p) in
def intPt (y : ι → ℤ) : WittPt p ι K := fun l => (y l : WittVector p K)

def WittPt.frobIter {S : Type} [CommRing S] (i : ι → ℕ) (z : WittPt p ι S) : WittPt p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def indWt [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def eqOneDef (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def oneCastSuccOne {n : ℕ} (v : Fin 6 × Fin n) : VarT (eqOneDef n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [eqOneDef, this]⟩

def zeroEqOneJet (n : ℕ) : VarT (eqOneDef n) := ⟨(6, 0), by simp [eqOneDef]⟩

end CoreLib.JetTheory.Jet
