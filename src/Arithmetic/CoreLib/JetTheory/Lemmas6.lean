module
public import Arithmetic.CoreLib.JetTheory.SumMemUpperEndPowSub
public import Arithmetic.CoreLib.NSAbsFinEq.ExistsStructLam
public import Arithmetic.CoreLib.NSAbsFinEq.AddFintypeSumMemPow
public import Arithmetic.CoreLib.ModP.MulLog
public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2
import Arithmetic.CoreLib.NSAbsFinEq.AddFintypeOnePowOne
import Arithmetic.CoreLib.JetTheory.EqGtDistSingle
import Arithmetic.CoreLib.JetTheory.AddFintypeLamStruct

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open NSAbsFinEq NSAbsFinEq.NSEq21

theorem of_exists_impImp {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) (imp4 imp8 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, Struct71 (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => imp4 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (h6 : Tendsto (fun i => imp8 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.comapEqGtOneDef, AddFintypeDecidableEq (ζ p) (imp4 p.1) (imp8 p.1) (S.lam p.1))
    (imp2 : ∀ ε > 0, ∀ᶠ p in R.comapEqGtOneDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → Omega → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniform (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : ImpImp5 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.imp4 = imp4 ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ModP.ModPSystem p.2, Struct71 (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.comapEqGtOneDef, q p _ (ζ p)) → ∀ᶠ p in R.comapEqGtOneDef, q p _ (S'.ζ p) :=
  ⟨{ S with
      imp4 := imp4
      imp8 := imp8
      tendstoEqGtImpDiv := lim
      tendstoEqGt := h6
      ζ := ζ
      addFintype := zeta
      field123 := fun _ _ _ k _ x2 ha hε => NSAddFintypeLam.pred_imp_one_mul lim imp2 k x2 ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, NSAddFintypeLam.eq_gt_dist_single imp2 hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem eq_one_sub_pow {A : GlobalSystem} (d : DegreeFn A) {C} (hA : d.Struct65 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UltrafilterFilterLeAtTopImp) : ∃ S : ImpImp5 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.comapEqGtOneDef, Struct18 (S.ζ p) (S.imp4 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := NSAddFintypeLam.struct_eq_res_le (leImp_eq_gt_nonemptyImp d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have field167 := R.tendstoAtTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : ImpImp5 R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => fn289 b (R.J i)
    tendstoLamAtTop := tendsto_nat_ceil_atTop.comp ((tendsto_eq_gt_log_pow (by omega)).comp R.tendstoAtTop)
    leLam := field167.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans pow_le5
    atTopLamLe := by
      filter_upwards [field167, R.tendstoAtTop.eventually (log_pow_le_pow (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (le_log_pow_add ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    zeroLt7 := by nlinarith
    imp4 := fun i => pow2 (R.J i) (Λ (R.J i))
    imp8 := fun i => sumMemInvPowMulLogRatio (R.J i) (Λ (R.J i))
    tendstoEqGtImpDiv := hκ.comp R.tendsto_filter_atTop
    tendstoEqGt := hκ₁.comp R.tendsto_filter_atTop
    ζ := fun p => ζ (R.J p.1) p.2
    addFintype := addFintype_one_pow_one hT
    field123 := fun _ _ _ k _ x2 ha hε => pred_one_pow_one hT hκ k x2 ha hε
    lift := fun _ hz j => aux345 hA hb hT hκ hz j }
  have lim := NSAddFintypeLam.tendsto_eq_gt_div2 (g := fun J => sumMemUpperEndPowSub (invPow J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => NSAddFintypeLam.sum_mem_pow_mul (zero_invPow_and_invPow_one h.field167).1 (zero_invPow_and_invPow_one h.field167).2 fun l hl => (h.mem l hl).1)
  have h6 := NSAddFintypeLam.tendsto_eq_gt_div2 (g := fun J => sumMemUpperEnd (invPow J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        NSAddFintypeLam.sum_mem_mul_logRatio (zero_invPow_and_invPow_one h.field167).1 (zero_invPow_and_invPow_one h.field167).2 fun l hl => (h.mem l hl).1)
  have field38 : ∀ᶠ p in R.comapEqGtOneDef, NSAddFintypeLam.AddFintypeLamStruct (invPow (R.J p.1)) (Λ (R.J p.1)) (fn289 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [one_pow_le_and, R.tendsto_comapEq_filter.eventually (fn164 both)] with p window h using h.2 p.2 window.1 window.2
  have small := (tendsto_invPow_atTop_zero.const_mul √(2 * R.n)).comp (R.tendsto_filter_atTop.comp R.tendsto_comapEq_filter)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, imp4, keep⟩ := of_exists_impImp S (fun i => sumMemUpperEndPowSub (invPow (R.J i)) (Λ (R.J i)))
    (fun i => sumMemUpperEnd (invPow (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendsto_filter_atTop)
    (h6.comp R.tendsto_filter_atTop) (field38.mono fun _ h => h.addFintype) fun ε hε => by
      filter_upwards [field38, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.imp2 E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [imp4]
  exact keep (fun p _ ξ => Struct18 ξ (sumMemUpperEndPowSub (invPow (R.J p.1)) (Λ (R.J p.1)))) (field38.mono fun _ h => h.exact)

end CoreLib.JetTheory
