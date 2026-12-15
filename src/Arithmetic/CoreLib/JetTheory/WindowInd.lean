module
public import Arithmetic.CoreLib.JetTheory.LtZeroDefLowImpGe
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSGeneralPosition
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n j j' : ℕ}

inductive GeneralPosition (D : ImpGeZeroImpOmega W) (E : Omega → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | fn125 {η l : ℝ} (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) (L : Zero4 D η l) {j : ℕ} (hj : j ≤ n) :
      GeneralPosition D E ((L.G j).up n E) (low D n (windowInd η l) j E)
  | top : GeneralPosition D E (ofRV W E) (ofRV W E)

structure fn2 (D : ImpGeZeroImpOmega W) (γ : ℝ → ℝ≥0) (X : ∀ j, OmegaImpZMod W j) : Prop where
  field44 : AdmissibleWt p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : Omega → ZMod (p ^ n)⦄, IsUniform E → Span (GeneralPosition D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, IsUniform E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : ImpGeZeroImpOmega W} [W.IsDense] {E : Omega → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, OmegaImpZMod W j}

omit [W.IsDense] in
theorem eq378 (x : OmegaImpZMod W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => truncMod_eq2 _)

theorem inner__ofRV_low_eq (hp : 7 ≤ p) (hE : IsUniform E) (h : AdmissibleWt p γ) (hj : j ≤ n) :
    inner_ (ofRV W E) (low D n γ j E) = j * integralRestrictIcoDef p γ := by
  have one : ofRV W E = low D n 1 n E := by
    rw [← eq_gt_one_eq_ofRV (D := D) hE]
    exact NSGeneralPosition2.eq261 (fun i hi => by simp [ltZeroDefLowImpGe, hi]) E
  rw [one, inner__eq2 hp hE NSGeneralPosition2.admissibleWt_one h le_rfl, min_eq_right hj]
  simp [integralMulRestrictIco, integralRestrictIcoDef]

variable (D) in
theorem bigSum_oppositeFlat (hp : 7 ≤ p) (hE : IsUniform E) : ∃ x2, OppositeFlatZeroMem (bigSumRangeEq2 W n E) x2 (NSGeneralPosition2.absExistsAdmissibleWtAndEq D E) (GeneralPosition D E) := by
  obtain ⟨x2, opposite2, pred5⟩ := aux503 D hE
  have mass : ∀ {η l : ℝ} (h : ModP.Struct39 p η l) (L : Zero4 D η l) {j : ℕ} (hj : j ≤ n),
      inner_ (ofRV W E) (low D n (windowInd η l) j E) = inner_ (ofRV W E) ((L.G j).up n E) := fun h L j hj => by
    rw [inner__ofRV_low_eq hp hE (admissibleWt_windowInd _ _) hj, ((L.good j).bigSum_eq_gt_lt h hj).2.2.2.2.1 E hE, integralRestrictIcoDef, h.integral_windowInd_eq_logRatio_integral.1]
  refine ⟨x2, opposite2, NSGeneralPosition2.zeroMem_absExists2 hE, pred5, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | fn125 h hI L hj => exact low_mem (admissibleWt_windowInd _ _) _
    | top => exact ⟨_, fun _ => NSGeneralPosition2.admissibleWt_one, (eq_gt_one_eq_ofRV hE).symm⟩
  · cases hx with
    | fn125 h hI L hj => exact bigSum_low_windowInd h L hj hE
    | top => exact Eq7.aux37 _ _
  · cases hx with
    | fn125 h hI L hj =>
      cases hx' with
      | fn125 h' hI' L' hj' =>
        rw [inner__eq_min_mul h h' hI hI' L L' hj hj' hE, inner__eq2 hp hE (admissibleWt_windowInd _ _) (admissibleWt_windowInd _ _) hj]
      | top => rw [inner__eq_inner_, mass h L hj, inner__eq_inner_]
    | top =>
      cases hx' with
      | fn125 h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace fn2
variable (hp : 7 ≤ p) (F : fn2 D γ X)
include hp F
theorem imp2 (hj : j ≤ n) (hE : IsUniform E) : Eq7 (bigSumRangeEq2 W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := bigSum_oppositeFlat D hp hE
  G.aux369 (F.span hj hE)
theorem inner__eq (F' : fn2 D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniform E) :
    inner_ ((X j).up n E) ((X' j').up n E) = inner_ (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := bigSum_oppositeFlat D hp hE
  G.inner__eq_inner_11 (F.span hj hE) (F'.span hj' hE)
theorem totalOf (hj : j ≤ n) (hE : IsUniform E) : inner_ (ofRV W E) ((X j).up n E) = inner_ (ofRV W E) (low D n γ j E) :=
  let ⟨_, G⟩ := bigSum_oppositeFlat D hp hE
  G.inner__eq_inner_11 (.gen .top) (F.span hj hE)
theorem dist_eq_dist10 (F' : fn2 D γ' X') (hj : j ≤ n) (hE : IsUniform E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2,
    F.inner__eq hp F hj hj hE, F'.inner__eq hp F' hj hj hE, F.inner__eq hp F' hj hj hE]
end fn2

theorem inPolar7 (hp : 7 ≤ p) (hE : IsUniform E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, AdmissibleWt p (δ i)) {x : W.M.F}
    (h : Eq7 (bigSumRangeEq2 W n E) x (fn244 D n δ E)) : InPolar x := by
  simpa using (Eq7.pDigit hE (by omega) hδ h).1 0

theorem fn2.eqvIsEqvIsEqvIs (hp : 7 ≤ p) (F : fn2 D γ X) (hj : j ≤ n) : EqvIsUniformImp ((X j).up n) :=
  ⟨(F.eqv j).comp (cardDiv_truncMod_zMod_pow hj), fun _ hE => inPolar7 hp hE (admissibleWt_ltZero F.field44 j) (F.imp2 hp hj hE)⟩

theorem windowInd2 {η l : ℝ} (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) (L : Zero4 D η l) : fn2 D (windowInd η l) L.G where
  field44 := admissibleWt_windowInd η l
  span _ _ hj _ _ := .gen (.fn125 h hI L hj)
  eqv j := (L.good j).eqvIsEqvIsEqvIs.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := struct_zMod_pow2 h L i

theorem aux500 : fn2 D 0 fun _ _ => 0 where
  field44 := NSGeneralPosition2.admissibleWt_zero
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← NSGeneralPosition2.zero_eq_zero19 (D := D) hE]
      exact NSGeneralPosition2.eq261 (fun i _ => by simp [ltZeroDefLowImpGe]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := smul_zero_eq_zero3 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem fn2.smul (F : fn2 D γ X) (c : ℝ≥0) : fn2 D (c • γ) fun j E => c • X j E where
  field44 := F.field44.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← NSGeneralPosition2.smul_eq_smul23 hE (admissibleWt_ltZero F.field44 j)]
      exact NSGeneralPosition2.eq261 (fun i _ => by simp [ltZeroDefLowImpGe]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem eq508 {κ : ZMod (p ^ n)} {x x' y y' : OmegaImpZMod W n} (hx : EqvIsUniformImp x) (hx' : EqvIsUniformImp x')
    (hxx : ∀ E, IsUniform E → InPolar (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : NSGeneralPosition2.Struct49 κ x y) (s' : NSGeneralPosition2.Struct49 κ x' y') :
    NSGeneralPosition2.Struct49 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have elimEqGtInlElim : ∀ {L}, IsUniform (paired L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 hL
    exact (dist_pow_eq_dist4 ind (hx.inPolar _ h₁) (hx'.inPolar _ h₁) (hxx _ h₁) (hx.eqv.dependsOnRV h₁) (hx'.eqv.dependsOnRV h₁) (hy.dependsOnRV h₂)
      (hy'.dependsOnRV h₂)).2.2.symm
  beta_reduce
  rw [elimEqGtInlElim hE, elimEqGtInlElim (NSGeneralPosition2.isUniform_paired_eq_gt_add_mul hE κ), s E E' hE, s' E E' hE]

theorem fn2.box (hp : 7 ≤ p) (F : fn2 D γ X) (F' : fn2 D γ' X') : fn2 D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : Omega → ZMod (p ^ n)⦄, IsUniform E →
      Span (GeneralPosition D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (add_eq_and_smul (admissibleWt_ltZero F.field44 j) (admissibleWt_ltZero F'.field44 j) 1 hE).1]
      exact NSGeneralPosition2.eq261 (fun i _ => by by_cases hi : i < j <;> simp [ltZeroDefLowImpGe, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    field44 := F.field44.add F'.field44
    span := span
    eqv j g E hE := by rw [smulEqSmul, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := eq508 (F.eqvIsEqvIsEqvIs hp hj) (F'.eqvIsEqvIsEqvIs hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := bigSum_oppositeFlat D hp hE
        inPolar7 hp hE (admissibleWt_ltZero (F.field44.add F'.field44) j) (G.aux369 (span hj hE)))
      (F.eqvIsEqvIsEqvIs hp hj').eqv (F'.eqvIsEqvIsEqvIs hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem and_integralSub_lt (hp : 7 ≤ p) (h : AdmissibleWtAndNot_mem p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, fn2 D γ' X ∧ integralSubPow p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := struct_and_window_subset hp h hε
  obtain ⟨X, F⟩ : ∃ X, fn2 D (∑ i, c i • windowInd (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, fn2 D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, aux500⟩ fun i _ => ?_
    obtain ⟨L⟩ := zero_zero (D := D) (par i).1
    exact ⟨_, (windowInd2 (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end CoreLib.JetTheory.NSGeneralPosition
