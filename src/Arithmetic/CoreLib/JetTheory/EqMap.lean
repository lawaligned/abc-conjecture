module
public import Arithmetic.CoreLib.JetTheory.Jet.Basic
import Arithmetic.CoreLib.JetTheory.ProdMemRange

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def fn13 (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure ZeroEqOneEqOne (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    fn13 c n (ξ + η) ν = fn13 c n ξ ν * fn13 c n η ν

theorem eq_map (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (fn13 c n ξ ν) = fn13 c n (WittVector.map f ξ) (f ν) := by
  simp [fn13, WittVector.map_coeff]

theorem zeroEq2 : ∃ c, ZeroEqOneEqOne p c := by
  obtain ⟨b, h6, hb1, hb⟩ := NSPowDvdMul.zero_eq_one_and p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [h6, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [fn13, NSPowDvdMul.prodMemRange, hf] using NSPowDvdMul.prodMem_eq_gt_add h6 (hb n) f hν ξ η

end CoreLib.JetTheory.Jet
