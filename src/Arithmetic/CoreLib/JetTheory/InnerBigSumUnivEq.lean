module
public import Arithmetic.CoreLib.JetTheory.StructZModPowMul
import Arithmetic.CoreLib.ModP.LeTruncModEq
import Arithmetic.CoreLib.ModP.IndepPaired
import Arithmetic.CoreLib.ModP.AdmissibleWt

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSBigSumUniv
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {γ γ' : ℝ → ℝ≥0}

theorem le123 (h : AdmissibleWtAndNot_mem p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, isHomogeneousSubOne2⟩ := h.1.le151
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ iooDivDef p
  · have pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact isHomogeneousSubOne2 μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le

theorem isUniform_zero_eq_gt {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (Omega → Γ) → W.M.F} {Z : Omega → Δ} {y : W.M.F}
    {s : Finset σ} {f : σ → Δ → Γ} (h : ∀ l ∈ s, IsUniformImpIndep 0 x Z (f l) y) :
    IsUniformImpIndep 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨x2, x3⟩ := NSPred10.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ x2 x3)
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]

variable (S : ImpImp4 D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → Omega → ZMod (p ^ n)}
  {j j' : σ → ℕ}

omit [W.IsDense] in
theorem cone_existsLe (hγ : AdmissibleWtAndNot_mem p γ) (hi : i ≤ n) (E : Omega → ZMod (p ^ n)) : Cone (S.existsLe n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem cone_existsLe_ofRV (E : Omega → ZMod (p ^ n)) : Cone (S.existsLe n E) (ofRV W E) := .gen (.inr (.inr rfl))

variable (eqGt5 : IsUniform fun ω l => Z l ω)
include eqGt5

theorem inner__bigSum_univ_bigSum {x y : σ → W.M.F} (hx : ∀ l, Cone (S.existsLe n (Z l)) (x l)) (hy : ∀ l, Cone (S.existsLe n (Z l)) (y l)) :
    inner_ (bigSum Finset.univ x) (bigSum Finset.univ y) = ∑ l, inner_ (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, neImpImp⟩ := S.inner__eq_zero_of_exists_set eqGt5
  rw [flat.inner__bigSum_eq_sum_mem_sum_mem (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => neImpImp l k _ _ e.symm (hx l) (hy k)) (by simp)

theorem inner__bigSum_univ_eq (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    inner_ (bigSum Finset.univ fun l => S.G γ n (j l) (Z l)) (bigSum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      integralMulRestrictIco p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [inner__bigSum_univ_bigSum S eqGt5 (fun l => cone_existsLe S hγ (hj l) _) fun l => cone_existsLe S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((isUniform_eq_gt_iff.1 eqGt5).1 l)

theorem inner__ofRV_eq_gt (hγ : AdmissibleWtAndNot_mem p γ) (hj : ∀ l, j l ≤ n) :
    inner_ (ofRV W fun ω l => Z l ω) (bigSum Finset.univ fun l => S.G γ n (j l) (Z l)) = integralRestrictIcoDef p γ * ∑ l, (j l : ℝ) := by
  rw [ofRV_eq_bigSum_eq eqGt5 Finset.univ fun _ _ => by simp [funext_iff],
    inner__bigSum_univ_bigSum S eqGt5 (fun l => cone_existsLe_ofRV S _) fun l => cone_existsLe S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.inner_OfRV hγ (hj l) ((isUniform_eq_gt_iff.1 eqGt5).1 l)

theorem inPolar_bigSum_univ_eq (hγ : AdmissibleWtAndNot_mem p γ) (hj : ∀ l, j l ≤ n) : InPolar (bigSum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    DependsOnRV (fun ω l => Z l ω) (bigSum Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.inner__eq_zero_of_exists_set eqGt5
  hN _ (flat.bigSum_mem fun l _ => mem l _ (cone_existsLe S hγ (hj l) _))

theorem bigSum_univ_eq_gt_eq_bigSum_univ (hγ : AdmissibleWtAndNot_mem p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (bigSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      bigSum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.inner__eq_zero_of_exists_set eqGt5
  flat.bigSum_univ_eq_bigSum e (fun l => mem l _ (cone_existsLe S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.zeroEqZero hγ ((isUniform_eq_gt_iff.1 eqGt5).1 l)]

theorem isUniform_zero_eq_gt_eq_gt_mul (hγ : AdmissibleWtAndNot_mem p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : IsUniformImpIndep 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c * z l)
      (bigSum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.inner__eq_zero_of_exists_set eqGt5
  have mem' : ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (cone_existsLe S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), bigSum_insert_eq_bigSum flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine IsUniformImpIndep.box (S.eqvIs3 hγ hi) (hN _ (mem' l)).2 (hN _ (flat.bigSum_mem fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.struct_zMod_pow_mul2 hγ hi (hj l) (by omega) χ E (Z l) (isUniform_paired_iff_isUniform.2 ⟨hE, (isUniform_eq_gt_iff.1 eqGt5).1 l,
    ind.mono (NSPred10.factorsThru3 E) fun _ _ e => congrFun e l⟩)

theorem mul_integralMul_le_inner__eq_gt_sum (hγ : AdmissibleWtAndNot_mem p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : IsUniform fun ω => ∑ l, c l * Z l ω) :
    i * integralMulRestrictIco p γ γ ≤ inner_ (S.G γ n i fun ω => ∑ l, c l * Z l ω) (bigSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, isHomogeneousSubOne2⟩ := le123 hγ
  have key := nrm_comp_pow_sub (S.eqvIs3 hγ hi) (S.ofRV3 hγ isHomogeneousSubOne2 hi) eqGt5.1 (f := fun z => ∑ l, c l * z l) hA
    (inPolar_bigSum_univ_eq S eqGt5 hγ hj).2 (isUniform_zero_eq_gt fun l _ => isUniform_zero_eq_gt_eq_gt_mul S eqGt5 hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, inner__eq_nrm_pow2] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key

end CoreLib.JetTheory.NSBigSumUniv
