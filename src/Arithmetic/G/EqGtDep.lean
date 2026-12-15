import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.ListTermConstraint
import Arithmetic.CoreLib.JetTheory.StructJetTheory

open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic2.G
open CoreLib CoreLib.NSAbsFinEq
open CoreLib.JetTheory (Term fn292 ZeroZero2)

section Sec57
variable {ι : Type} (dep : ι → ℕ)

abbrev Struct4 : Type := JetTheory.Jet.VarT dep

def Struct4.eq38 {dep : ι → ℕ} (β : Struct4 dep) : ι := β.1.1

def Struct4.eq40 {dep : ι → ℕ} (β : Struct4 dep) : ℕ := β.1.2

abbrev bool : Type := Struct4 dep × Bool

def absEqGt {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : bool dep → M) : bool dep → M
  | (β, false) => E (β, false) + y (Struct4.eq38 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : Struct4 dep → ℝ≥0) : bool dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = Struct4.eq40 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def o097893 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : Struct4 dep => Struct4.eq38 β ∈ T).card

structure StructImpGeZero (V : Type) where
  y : V
  s : Struct4 dep → ℝ≥0
  t : Struct4 dep → ℝ≥0
  β : ℝ

variable {dep}

def StructImpGeZero.map {V V' : Type} (f : V → V') (x : StructImpGeZero dep V) : StructImpGeZero dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def absEqStepMul [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p}
    {n : ℕ} (ζ : NSAbsFinEq.Struct71 W n) (E : bool dep → ModP.Omega → ZMod (p ^ n)) (σ : ℝ)
    (x : StructImpGeZero dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (absEqGt dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def absEqGtAbsEq {V V' : Type} (f : V → V') : Constraint ι V → Constraint ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace ZeroZero2
variable (dep) (s : ZeroZero2) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def fn269 (β : Struct4 dep) (α : ℝ) : StructImpGeZero dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def zero3 (ω : ι → ℝ≥0) (γ : ℝ) : StructImpGeZero dep V := ⟨0, 0, fun β => ω (Struct4.eq38 β), γ * s.N⟩

def imp2 (z : V) (T : Finset ι) (θ : ℝ) : StructImpGeZero dep V :=
  ⟨z, fun β => if Struct4.eq38 β ∈ T then 1 else 0, 0, o097893 dep T * s.A - θ * s.N⟩

def atomDepAtom (β : Struct4 dep) : Term (StructImpGeZero dep V) := .atom (fn269 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : Term (StructImpGeZero dep V) :=
  match (Finset.univ : Finset (Struct4 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .foldrInfSection (atomDepAtom dep s β) (l.map (atomDepAtom dep s))

def Alg : Term (StructImpGeZero dep V) :=
  M dep s ⊓ .foldrSupDef (.atom (zero3 dep s 1 1)) ((Finset.univ : Finset (Struct4 dep)).toList.map fun β =>
    .atom (fn269 dep β (s.A + s.ε * s.N)))

def S : Constraint ι V → Term (StructImpGeZero dep V)
  | .t z T θ => (M dep s ⊓ .atom (imp2 dep s z T θ)) ⊔ Alg dep s
  | .c ω γ => (M dep s ⊓ .atom (zero3 dep s ω γ)) ⊔ Alg dep s

end ZeroZero2

end Sec57

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ModP.ModPSystem p} {n : ℕ}

def eqGtDep (s : ZeroZero2) (ζ : NSAbsFinEq.Struct71 W n) (E : bool dep → ModP.Omega → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : Term (Constraint ι V)) : W.M.Sub Unit :=
  (x.aux35 fun a => ZeroZero2.S dep s (absEqGtAbsEq (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (absEqStepMul ζ E σ)

end Mod

end Arithmetic2.G
