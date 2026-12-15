import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.BigSumAddOneBigSumUnivBigSumUniv

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero8
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem eq4 (h : ModP.Struct39 p η l) (L : Zero4 D η l) (i : Fin n) :
    EqvIsUniformImp (fun A : Omega → ZMod (p ^ n) => toNNRealDefAddMul η l • (L.G (n - i)).up n A) ∧
      Le (fun A : Omega → ZMod (p ^ n) => toNNRealDefAddMul η l • (L.G (n - i)).up n A) fun A => toNNRealDefAddMul η l • ofRV W A := by
  obtain ⟨eqvIsEqvIsEqvIs, -, le, -⟩ := And3.bigSum_eq_gt_lt h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, eqvIsEqvIsEqvIs.eqv g E hE], fun E hE => (eqvIsEqvIsEqvIs.inPolar E hE).smul _⟩, le.smul _⟩

theorem eqv_eqGt (h : ModP.Struct39 p η l) (L : Zero4 D η l) : Eqv (eqGt11 L n) := fun g E hE => by
  rw [eqGt11, eqGt11, smul_bigSum_eq_bigSum]
  exact bigSum_eq_bigSum4 fun i _ => (eq4 h L i).1.eqv g _ (((isUniform_eq_gt_iff (E := fun i ω => E ω i)).1 hE).1 i)

theorem eqGt_eqGt_eqGt (h : ModP.Struct39 p η l) (L : Zero4 D η l) : Le (eqGt11 L n) fun E => toNNRealDefAddMul η l • ofRV W E :=
    fun E E' hE => by
  have eqGtEqGt3 : IsUniform fun ω (i : Fin n) => (E ω i, E' ω i) :=
    NSImpFinSize.isUniform17 hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨isUniform, ind⟩ := (isUniform_eq_gt_iff (E := fun i ω => (E ω i, E' ω i))).1 eqGtEqGt3
  have one := fun i => isUniform_paired_iff_isUniform.1 (isUniform i)
  have one3 := fun i => NSLam.shift (one i).1 (one i).2.2 (NSLam.factorsThru3 (fun ω => E' ω i))
  beta_reduce
  rw [ofRV_eq_bigSum_eq (W := W) (e := fun i ω => E' ω i) (isUniform_paired_iff_isUniform.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : Omega → Fin n → ZMod (p ^ n), (∀ i, IsUniform (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      FactorsThru (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      eqGt11 L n A ⊞₂ toNNRealDefAddMul η l • bigSum Finset.univ (fun i => ofRV W fun ω => E' ω i) =
        bigSum Finset.univ fun i : Fin n => toNNRealDefAddMul η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ toNNRealDefAddMul η l • ofRV W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (eq4 h L i).1.eqv.dependsOnRV (hA i).1
    have hV := fun i => dependsOnRV_ofRV (W := W) (one i).2.1.1
    refine bigSum_univ_smul_bigSum ind (fun i => ⟨(eq4 h L i).1.inPolar _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨inPolar_ofRV3 (one i).2.1.1, (hV i).mono (NSLam.factorsThru_paired _ _)⟩) (fun i => ?_) _
    exact (projAbs_eq_projAbs_and (hA i).2.1 ((eq4 h L i).1.inPolar _ (hA i).1) (hx i) (hV i)).2 (inPolar_ofRV3 (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(one3 i).1, (one3 i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, NSLam.factorsThru_paired3 _ _⟩]
  exact bigSum_eq_bigSum4 fun i _ => eq_gt_add_smul (eq4 h L i).1.eqv (eq4 h L i).2 (one i).1 (one i).2.2 id

end FactPrimeNeZero8

theorem factPrime19 : FactPrimeNeZero8 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : FactorsThru (fun ω (i : Fin n) => ch.X i ω) (coordsOn I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact eq_gt_add_smul (FactPrimeNeZero8.eqv_eqGt h L) (FactPrimeNeZero8.eqGt_eqGt_eqGt h L) hE (hind.mono (NSLam.factorsThru3 E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end Arithmetic2.E.NSIsUniformP
