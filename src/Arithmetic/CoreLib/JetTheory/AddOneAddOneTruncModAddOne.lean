module
public import Arithmetic.CoreLib.JetTheory.OmitNeZeroTheorem
public import Arithmetic.CoreLib.JetTheory.ZeroMemAbsConeExistsFin
public import Arithmetic.CoreLib.JetTheory.ExistsFinSpanAbsEqAdd
import Arithmetic.CoreLib.JetTheory.ExistsAbsBasisVecOneVecPow

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ iooDivDef p) {lam : ℝ≥0} (ok : IsValid p (fn231 U) lam)
namespace ImpImp4
include hU hI ok

theorem massTotal_integralMul_existsFin_lam2 (m : ℕ) (ι : ℕ ↪ ℕ) : MassTotal m (integralMulRestrictIco p (fn231 U) (fn231 U)) (S.existsFinExistsLe (fn231 U) lam ι) where
  toMassTotalOfEq := S.massTotal_integralMul_existsFin_lam ok
  flat := S.zeroMem_abs_cone_existsFin ok
  normal := S.pred78 ok
  base g := (S.eqEq16 hU hI ok g).1
  zMod2 g := (S.eqEq16 hU hI ok g).2

theorem unit_eq_of_exists_finSystem (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : FinSystem.{0} (Fbar p)) (X : ActSysActionStruct m Ω (integralMulRestrictIco p (fn231 U) (fn231 U)))
    (φ : Ω.toLatticeSystem.Hom W.M.toLatticeSystem) (hφ : FinSystem.FintypeSubDimOf φ),
      ∀ N, OrAtTopDef N → FinSystem.fn101 φ (hφ Unit) (X.ζ N) = S.existsFinExistsLe (fn231 U) lam ι N :=
  JetTheory.unit_eq_of_exists_finSystem (S.massTotal_integralMul_existsFin_lam2 hU hI ok m ι) (S.fintypeMatrix_eq_gt_eq ok) fun l _ hj => S.aux503 ok l hj

omit hU hI in
private theorem smul_existsFin_lam_addMul {m : ℕ} (ι : ℕ ↪ ℕ) (g : Ren) {a : VecPow p m} (ha : ExistsAbsEqZero a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.existsFinExistsLe (fn231 U) lam ι (addMul a i) = S.G (fn231 U) (m + 1) i (permute g (linFormDefOneDef ι a)) := by
  rw [S.existsFin_lam_eq_existsFin2 (addMul4 a i), S.existsFin_addMul_eq_add ok.pf ha hi, (S.eqvIs3 ok.pf hi).eqv g _ (isUniform_linForm ha)]

omit hU hI in
private theorem inner__existsFin_lam_existsFin {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : Struct50 p m} {N' : Struct50 p m'}
    (hN : OrAtTopDef N) (hN' : OrAtTopDef N') : inner_ (S.existsFinExistsLe (fn231 U) lam ι N) (S.existsFinExistsLe (fn231 U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.inPolar_existsFin_lam_and ok hN
  let ⟨_, _, field137⟩ := S.inPolar_existsFin_lam_and ok hN'
  inner__eq_zero22 (disjoint_rangeImage h _ _ _ _) n on field137

variable [NeZero p]

omit hU hI in
private theorem add_one_add_one_truncMod_add_one {m n : ℕ} (hm : m < n) {L : Omega → ZMod (p ^ n)} (hL : IsUniform fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (fn231 U) (m + 1) (i + 1) (truncMod p (m + 1) ∘ L) =
      S.eqGt3 (fn231 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.eqGt_single_eq_smul ok.pf hL, ← S.eq460 (Nat.succ_le_succ hi) hm]

theorem fn211 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → Omega → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : IsUniform fun ω α => E α ω) :
    Nonempty (ImpFinSystemZero (S.eqGt3 (fn231 U) n) (integralMulRestrictIco p (fn231 U) (fn231 U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := and_permute hj hE
  choose Ω X φ hφ e using fun β => S.unit_eq_of_exists_finSystem hU hI ok (j β) (ι β)
  have dimOf : ∀ β, FinSystem.FintypeSubDimOf ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.fintypeSubDimOf g)
  have val : ∀ β N, OrAtTopDef N → FinSystem.fn101 _ (dimOf β Unit) ((X β).ζ N) = g • S.existsFinExistsLe (fn231 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, dimOf, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', inner_SmulEqInner_]
    exact S.inner__existsFin_lam_existsFin ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (addMul4 _ _)), S.smul_existsFin_lam_addMul ok _ g (existsAbs_basisVec_zero_add _) (Nat.succ_le_succ hi),
      ← S.add_one_add_one_truncMod_add_one ok (hj β) (isUniform_unit_eq_gt hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [linFormDefOneDef, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt, linForm_single_one_eq, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      truncMod_add_eq_truncMod (hj β), truncMod_mul_eq_truncMod (hj β), Z, X]
  · rw [val β _ (.inl (addMul4 _ _)), S.smul_existsFin_lam_addMul ok _ g existsAbs_basisVec_one_vecPow (Nat.succ_le_succ hi),
      ← S.add_one_add_one_truncMod_add_one ok (hj β) (isUniform_unit_eq_gt_true hE β) hi, linFormDefOneDef, linForm_single_one_eq, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : Struct18 (S.eqGt3 (fn231 U) n) (integralMulRestrictIco p (fn231 U) (fn231 U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.addFintype ok.pf ok.le⟩
  normal _ a hE := S.pred_eqGt2 ok.pf hE a
  blocks := S.fn211 hU hI ok

end ImpImp4
end CoreLib.JetTheory
