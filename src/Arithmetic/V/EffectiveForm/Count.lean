import Arithmetic.V.EffectiveForm.AlgOfSize

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open MvPolynomial

structure FieldCharZeroFintype : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] FieldCharZeroFintype.field FieldCharZeroFintype.charZero FieldCharZeroFintype.fintype

def FieldCharZeroFintype.fn2 (E : FieldCharZeroFintype) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace Pred13
variable (G : ℕ → ℕ)

def FieldCharAlgOfSizeImp : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (a b : E.K), AlgOfSize g E.y a → AlgOfSize g E.y b →
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧ AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)

def FieldCharImpAlgOfSize : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x → AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det

def Count2 : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.fn2 g z →
  Fintype.card E.τ < Fintype.card ι → Exceptional (G g) z

def Pred39 : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.fn2 g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z

def FieldCharFintypeImpNotAlgebraicIndependent : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.fn2 g c → E.fn2 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def FintypePolynomialMvPolynomial : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → NatDegreeLeAndBounded2Coeff g W → W.eval q = 0 → Bounded2 (G g) q

def FieldCharCardLe : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → AlgOfSize g E.y x →
  QuotOfSize (G g) E.y x

def ImpFintypeImp2 : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def FieldCharIntermediateFieldFintype : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.fn2 g z → AlgOfSize g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.fn2 g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x

def Span : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.fn2 g c → E.fn2 g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def Struct27 : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  Bounded2 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def FieldCharDerivationEq : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.fn2 g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)

def FieldCharImpMvPolynomial : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → Bounded2 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ Bounded2 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def FintypeOptionImp : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, Bounded2 g (f o)) → Exceptional (G g) f

def Field2 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), Not_memAevalEq T ρ x →
  Exceptional g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    AlgOfSize g (fun t : T => x t) (aeval x h)

def Pred22 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded2 g (ρ i)) → Not_memAevalEq T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)

def Pred32 : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.fn2 g c → E.fn2 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.fn2 (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def FieldAlgebraFinite : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.fn2 g c → E.fn2 g z → AlgOfSize g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def FieldCharFintypeImpIsAlgebraicGen : Prop := ∀ (E : FieldCharZeroFintype) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.fn2 g c → E.fn2 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def Struct52 : Prop := FieldCharAlgOfSizeImp G ∧ FieldCharImpAlgOfSize G ∧ Pred39 G ∧ FieldCharFintypeImpNotAlgebraicIndependent G ∧ Quot G ∧ Span G ∧ Struct27 G ∧ FieldCharDerivationEq G ∧
  FieldCharImpMvPolynomial G ∧ Pred22 G ∧ Integral G ∧ FieldCharFintypeImpIsAlgebraicGen G

def LiftImpFieldChar : Prop := ∀ G G', Lift G G' → FieldCharAlgOfSizeImp G'
def AndJumpOneImpFieldCharImp : Prop := ∀ G G', AndJumpPow 1 G G' → FieldCharAlgOfSizeImp G → FieldCharImpAlgOfSize G'
def LiftImpCount2 : Prop := ∀ G G', Lift G G' → Count2 G'
def LiftImpFieldCharImpCount2 : Prop := ∀ G G', Lift G G' → FieldCharAlgOfSizeImp G → Count2 G → Pred39 G'
def LiftImpPred : Prop := ∀ G G', Lift G G' → Pred39 G → FieldCharFintypeImpNotAlgebraicIndependent G'
def LiftImpFintypePolynomial : Prop := ∀ G G', Lift G G' → FintypePolynomialMvPolynomial G'
def LiftImpFintypePolynomialImpFieldChar : Prop := ∀ G G', Lift G G' → FintypePolynomialMvPolynomial G → FieldCharCardLe G'
def LiftImpFieldChar3 : Prop := ∀ G G', Lift G G' → FieldCharAlgOfSizeImp G → FieldCharImpAlgOfSize G → ImpFintypeImp2 G'
def LiftImpFieldCharImpImpFintype : Prop := ∀ G G', Lift G G' → FieldCharAlgOfSizeImp G → ImpFintypeImp2 G → FieldCharIntermediateFieldFintype G'
def LiftImpFieldCharImpPred : Prop := ∀ G G', Lift G G' → FieldCharImpAlgOfSize G → Pred39 G → FieldCharCardLe G → FieldCharIntermediateFieldFintype G → Quot G'
def Imp11 : Prop := ∀ G G', Lift G G' → FieldCharAlgOfSizeImp G → FieldCharImpAlgOfSize G → Pred39 G → ImpFintypeImp2 G → FieldCharIntermediateFieldFintype G → Quot G → Span G'
def LiftImpStruct : Prop := ∀ G G', Lift G G' → Struct27 G'
def LiftImpFieldChar2 : Prop := ∀ G G', Lift G G' → FieldCharAlgOfSizeImp G → FieldCharImpAlgOfSize G → Struct27 G → FieldCharDerivationEq G'
def LiftImpFieldCharImpFieldChar : Prop := ∀ G G', Lift G G' → FieldCharImpAlgOfSize G → FieldCharImpMvPolynomial G'
def LiftImpCount2ImpFintypeOption : Prop := ∀ G G', Lift G G' → Count2 G → FintypeOptionImp G'
def LiftImpField : Prop := ∀ G G', Lift G G' → Field2 → FintypeOptionImp G → Pred22 G'
def AndJumpOneImp : Prop := ∀ G G', AndJumpPow 1 G G' → FieldCharAlgOfSizeImp G → FieldCharFintypeImpNotAlgebraicIndependent G → Pred32 G'
def LiftImpFieldAlgebra : Prop := ∀ G G', Lift G G' → FieldAlgebraFinite → FieldCharImpAlgOfSize G → FieldCharFintypeImpNotAlgebraicIndependent G → Span G →
  Pred32 G → Integral G'
def LiftImpFieldChar4 : Prop := ∀ G G', Lift G G' → FieldCharImpAlgOfSize G → FieldCharFintypeImpNotAlgebraicIndependent G → FieldCharFintypeImpIsAlgebraicGen G'

def LiftImpImpAndJump : Prop := LiftImpFieldChar → AndJumpOneImpFieldCharImp → LiftImpCount2 → LiftImpFieldCharImpCount2 → LiftImpPred → LiftImpFintypePolynomial → LiftImpFintypePolynomialImpFieldChar →
  LiftImpFieldChar3 → LiftImpFieldCharImpImpFintype → LiftImpFieldCharImpPred → Imp11 → LiftImpStruct → LiftImpFieldChar2 → LiftImpFieldCharImpFieldChar → LiftImpCount2ImpFintypeOption → Field2 → LiftImpField →
  AndJumpOneImp → FieldAlgebraFinite → LiftImpFieldAlgebra → LiftImpFieldChar4 → ∀ G G', AndJumpPow 3 G G' → Struct52 G'

end Pred13
end Arithmetic2.V.EffectiveForm
