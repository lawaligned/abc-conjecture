import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def iterateFrobeniusSubOne (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def genPtEqGtCoeffZero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    NSEq.AlgEqGt K n ι :=
  (genPt p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem iterateFrobenius_eq_coeff_zero {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : iterateFrobeniusSubOne p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
