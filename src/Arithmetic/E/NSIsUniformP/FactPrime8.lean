import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.PermutePairedEqPaired
import Arithmetic.CoreLib.ModP.IsUniformCoordOf
import Arithmetic.CoreLib.ModP.IndepPaired

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero14

theorem dist_bigSum_le_sum {X σ : Type} [MetricSpace X] [MetricCone X] [Convexity X] (s : Finset σ) (x y : σ → X) :
    dist (bigSum s x) (bigSum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [bigSum, bigSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_dist2 _ _ _ _).trans (add_le_add le_rfl ih)

theorem isUniform_eq_gt {k N : ℕ} [NeZero N] {E : Omega → Fin k → ZMod N} (hE : IsUniform E) (a : Fin k) :
    IsUniform fun ω => E ω a :=
  hE.comp (cardDiv2 (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem isUniform_eqCast {n N : ℕ} [NeZero N] {E : Omega → Fin (n + 1) → ZMod N} (hE : IsUniform E) (i : Fin n) (v : ℤ) :
    IsUniform (eqCastSuccAdd E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (cardDiv2 φ surj)

theorem lt4 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (tendstoAtTop : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (h6 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ tendstoAtTop (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast h6 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem name_ne_name {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : PosPath n q) {J : ℝ} (tendstoAtTop : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (h6 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := h6 a
  have := h6 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := lt4 tendstoAtTop hq h6 h' hb
    omega
  · have := lt4 tendstoAtTop hq h6 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense]

theorem smul_eqGt_eq_eqGt_permute {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) (h : ModP.Struct39 p η l)
    {F : Omega → Fin n → ZMod (p ^ n)} (hF : IsUniform F) (g : Ren) : g • eqGt11 L n F = eqGt11 L n (permute g F) := by
  rw [eqGt11, eqGt11, smul_bigSum_eq_bigSum]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).bigSum_eq_gt_lt h (Nat.sub_le n a)).1.eqv g _ (isUniform_eq_gt hF a)]
  rfl

theorem dist_toNN_smul_toNN {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : ImpGeZeroImpOmega W} (L : Zero4 D η l)
    (h : ModP.Struct39 p η l) (hN : LeSumAdd p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : Omega → ZMod (p ^ n)}
    (hA : IsUniform A) (hC : IsUniform C) (hτ : prOf (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (toNNRealDefAddMul η l • (L.G j).up n A) (toNNRealDefAddMul η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).bigSum_eq_gt_lt h hj
  have tendstoAtTop : 16 ≤ J := by nlinarith [hN.entropy.2.1, hN.entropy.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) tendstoAtTop
  have h8 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h9 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ h8 hi 3
    norm_num at this ⊢
    linarith
  have m := dist_le_mul_add2 (eqv_smul r.1.eqv (toNNRealDefAddMul η l)) (le_iff_le3.1 (r.2.2.1.smul (toNNRealDefAddMul η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.entropy.1.trans hN.entropy.2.2
  have hlo : (toNNRealDefAddMul η l : ℝ) ≤ l := by
    rw [toNNRealDefAddMul, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.zeroLt6, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.field119
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have relAlgDef : (0 : ℝ) ≤ toNNRealDefAddMul η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end FactPrimeNeZero14

theorem factPrime92 : FactPrimeNeZero14 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq h6 hI hu hA fn94 hE x2
  have tendstoAtTop : 16 ≤ J := by nlinarith [hN.entropy.2.1, hN.entropy.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h9 := (c.fn156 i).1
  have h10 := (c.fn156 i).2
  set g := (c.box i).g v with hg
  have r3 : Renaming g.1 I := by
    refine ((c.box i).eq_gt_eq_gt2 v).mono ?_
    rw [h9, h10]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → permute g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).permuteCoordOfField v
      rw [h10] at this
      rcases a with ⟨a, x3⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.permute_eq4 ((c.box i).eq_gt_eq_gt2 v) ?_ (dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _)
      rw [h9, h10, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨FactPrimeNeZero14.name_ne_name c hJ1 hq h6 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        FactPrimeNeZero14.name_ne_name c hJ1 hq h6 ha' a.2.le hi1⟩
  have h11 : permute g (c.X i) = fn210 (c.X i) fun ω => (v : ℤ) * toInt (c.X (i + 1)) ω := by
    have := (c.box i).permuteCoordOfFieldEqCoordOf v
    rw [h9, h10] at this
    exact this
  have h14 : ∀ a : ℕ, a ≤ n → FactorsThru (c.X a) (coordsOn I) := fun a ha =>
    NSOneAndImp.factorsThru_coordsOn ((dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      FactorsThru (fun ω a => zModDefOmega (p ^ n) (toInt (c.X (f a))) ω) (coordsOn I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((toInt (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((toInt (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [toInt, toInt, h14 _ (hf a) ω ω' e]
  have hB : IsUniform (eqCastSuccAdd E i v) := FactPrimeNeZero14.isUniform_eqCast hE i v
  have hBI : Indep (eqCastSuccAdd E i v) (coordsOn I) :=
    NSLam.indep7 x2 fun ω ω' e => by unfold eqCastSuccAdd; rw [e]
  have f3 : FactorsThru (coordsOn I) (permute g⁻¹ (coordsOn I)) := by
    have d : FactorsThru (permute g (coordsOn I)) (coordsOn I) :=
      NSOneAndImp.factorsThru_coordsOn (NSImpFinSize.dependsOn_permute_set_coordIdx r3 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [permute_inv_permute_eq2] using NSPred10.factorsThru_permute d g⁻¹
  have hF : IsUniform (permute g⁻¹ (eqCastSuccAdd E i v)) := hB.permute g⁻¹
  have hFI : Indep (permute g⁻¹ (eqCastSuccAdd E i v)) (coordsOn I) := NSLam.indep4 (hBI.permute g⁻¹) f3
  set F' : Omega → Fin n → ZMod (p ^ n) := fun ω a => permute g⁻¹ (eqCastSuccAdd E i v) ω a + zModDefOmega _ (toInt (c.X a)) ω with x4
  have hF' : IsUniform F' := (NSLam.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, smulEqSmul, smulEqSmul, FactPrimeNeZero14.smul_eqGt_eq_eqGt_permute L hP hF' g, FactPrimeNeZero14.smul_eqGt_eq_eqGt_permute L hP hF g,
    permute_inv_eq2] at key
  have hC : ∀ ω a, permute g F' ω a = eqCastSuccAdd E i v ω a + zModDefOmega _ (toInt (permute g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (permute_inv_eq2 g (eqCastSuccAdd E i v)) ω) a]
    rfl
  have hAU : IsUniform (eqCastSuccAdd (fun ω a => E ω a + zModDefOmega _ (toInt (c.X a)) ω) i v) :=
    FactPrimeNeZero14.isUniform_eqCast (NSLam.shift hE x2 (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => eqCastSuccAdd (fun ω a => E ω a + zModDefOmega _ (toInt (c.X a)) ω) i v ω a) =
      fun ω => permute g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [eqCastSuccAdd, ha]
  have h15 : c.name i ≠ c.name (i + 1) := FactPrimeNeZero14.name_ne_name c hJ1 hq h6 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * toInt (c.X (i + 1)) ω :=
    NSLam.indep4 (NSAbsPrOf.indep_coordOf h15) fun ω ω' e => by simp only [toInt, e]
  have h16 := prOf_eq_gt_ne3 (NSAbsPrOf.isUniform_coordOf3 (h6 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [toInt]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have h17 : ∀ ω, eqCastSuccAdd (fun ω a => E ω a + zModDefOmega _ (toInt (c.X a)) ω) i v ω i ≠ permute g F' ω i →
      toInt (fn210 (c.X i) fun ω => (v : ℤ) * toInt (c.X (i + 1)) ω) ω ≠ toInt (c.X i) ω + (v : ℤ) * toInt (c.X (i + 1)) ω := by
    intro ω h15 heq
    apply h15
    rw [hC, h11]
    have e1 : toInt (c.X (i.castSucc : ℕ)) ω = toInt (c.X i) ω := rfl
    have e2 : toInt (c.X (i.succ : ℕ)) ω = toInt (c.X (i + 1)) ω := rfl
    simp only [eqCastSuccAdd, zModDefOmega, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h18 : (0 : ℝ) < q i := by
      have := h6 i
      exact_mod_cast (by omega : 0 < q i)
    have x5 := hq i i.2
    have h19 : 0 < J := by linarith
    have h8 : 0 ≤ J⁻¹ := inv_nonneg.2 h19.le
    have h20 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one h8 h20 (by norm_num : 3 ≤ 5)
      have := pow_nonneg h8 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h18]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (NSLam.prOf_le_prOf h17).trans (h16.trans bound)
  refine (dist_triangle _ (eqGt11 L n (permute g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((dist_le_dist _ _ _).trans ((FactPrimeNeZero14.dist_bigSum_le_sum _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact FactPrimeNeZero14.dist_toNN_smul_toNN L hP hN (Nat.sub_le _ _) (FactPrimeNeZero14.isUniform_eq_gt hAU i)
    (FactPrimeNeZero14.isUniform_eq_gt (hF'.permute g) i) hτ

end Arithmetic2.E.NSIsUniformP
