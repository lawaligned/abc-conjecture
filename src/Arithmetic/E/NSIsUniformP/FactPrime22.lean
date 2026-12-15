import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP

namespace FactPrimeNeZero26
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ : Type} [Fintype Γ]

theorem eqvIs5 {x y : (Omega → Γ) → W.M.F} (h : ∀ E, IsUniform E → x E = y E) (hy : EqvIsUniformImp y) : EqvIsUniformImp x where
  eqv g E hE := by rw [h E hE, h _ (hE.permute g), hy.eqv g E hE]
  inPolar E hE := h E hE ▸ hy.inPolar E hE

theorem aux250 [AddCommGroup Γ] {x y z : (Omega → Γ) → W.M.F} (h : ∀ E, IsUniform E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show IsUniform fun ω => E ω + E' ω from (hE.isUniform_paired_eq_gt2 id).aux165), h E hE.aux165, hy E E' hE]

theorem eqvIs_eq_gt_smul2 {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) (c : ℝ≥0) : EqvIsUniformImp fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  inPolar E hE := (hx.inPolar E hE).smul c

theorem pre_one_eq_ofRVP {j : ℕ} (x : OmegaImpZMod W j) : pre 1 x = ofRVPDigitZero x :=
  funext fun L => by simp only [pre, ofRVPDigitZero, one_smul]

theorem pre_eq_gt_smul {j : ℕ} (c : ℝ≥0) (x : OmegaImpZMod W j) : pre c (fun E => c • x E) = fun E => c • ofRVPDigitZero x E :=
  funext fun L => by simp only [pre, ofRVPDigitZero, MetricCone.smul_eq_smul]

theorem aux_add_one_add {D : ImpGeZeroImpOmega W} {η l : ℝ} (L : Zero4 D η l) (i j : ℕ) :
    aux33 L (i + 1) (j + 1) = ofRVPDigitZero (aux33 L i j) := by
  simp only [aux33]

theorem eqvIs_aux_and_aux [NeZero p] [W.IsDense] (f3 : FactPrimeNeZero20) {D : ImpGeZeroImpOmega W} {η l : ℝ} (elimEqGtInlInr : ModP.Struct39 p η l)
    (L : Zero4 D η l) : ∀ i j, EqvIsUniformImp (aux33 L i j) ∧ Le (aux33 L i j) (ofRV W)
  | 0, j => ⟨(L.good j).eqvIsEqvIsEqvIs, (L.good j).ofRV4 elimEqGtInlInr⟩
  | i + 1, 0 => ⟨(L.good 0).eqvIsEqvIsEqvIs, (L.good 0).ofRV4 elimEqGtInlInr⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := eqvIs_aux_and_aux f3 elimEqGtInlInr L i j
    have h := f3 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one_eq_ofRVP, one_smul] at h
    rw [aux_add_one_add]
    exact ⟨h.1, h.2.1⟩

end FactPrimeNeZero26

open FactPrimeNeZero26 in
theorem factPrime42 (f4 : FactPrimeNeZero23) (f3 : FactPrimeNeZero20)
    (f5 : FactPrimeNeZero9) (f6 : FactPrimeNeZero19) : FactPrimeNeZero26 := by
  intro p _ _ W _ n i j l ρ t J η D L hN elimEqGtInlInr hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, f4 L hN elimEqGtInlInr hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (upperEndToNNRealDefToNNGe η l) q, f5 hN.le2 hN.sum hq, ?_⟩
    have eq := f6 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.eqvIsEqvIsEqvIs.2.2
    have hu := eqvIs_aux_and_aux f3 elimEqGtInlInr L i (j + 1)
    have h := f3 hm (aux298 (hq.eqvIsEqvIsEqvIs.2.2.eqv.smul ρ) l)
    refine ⟨eqvIs5 eq h.1, aux250 eq ?_⟩
    have := h.2.2 _ (eqvIs_eq_gt_smul2 hu.1 l) hle
    rwa [pre_eq_gt_smul] at this

end Arithmetic2.E.NSIsUniformP
