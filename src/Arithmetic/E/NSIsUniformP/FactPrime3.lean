import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero10

theorem zMod_isUniform_and_indep_of_exists_omega {N n : ℕ} [NeZero N] {Δ : Type} {E : Omega → Fin n → ZMod N} {Z : Omega → Δ} (hE : IsUniform E)
    (hi : Indep E Z) : ∃ E' : Omega → Fin (n + 1) → ZMod N, IsUniform E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := isUniform_and_indep_of_exists_omega (ZMod N) (hE.1.paired hi.2.1)
  have hFE : Indep F E := hFi.mono (NSImpFinSize.factorsThru3 F) (NSImpFinSize.factorsThru_paired3 E Z)
  have hu : IsUniform (paired E F) := isUniform_paired_iff_isUniform.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (paired E F) Z := (hFi.eq520 hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (NSImpFinSize.factorsThru3 Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (paired E F ω), NSImpFinSize.isUniform17 hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (NSImpFinSize.factorsThru3 Z), fun ω a => ?_⟩
  simp [e, paired]

end FactPrimeNeZero10

theorem factPrime18 (f3 : FactPrimeNeZero17) (f4 : FactPrimeNeZero14) : FactPrimeNeZero10 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq x2 hη hI hu hA hk hlk fn94 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.fn156 i).1]
      exact hI i (by omega)
    · rw [(c.fn156 i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, DependsOnRV (coordsOn I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).eq_gt_eq_gt2 (v a)).mono hsub).inv2).2 ω ω' e
  have h6 : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have h8 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h6 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨dependsOnRV_smul2 (dependsOnRV_eqGt h8 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', x3, hi', h9⟩ := FactPrimeNeZero10.zMod_isUniform_and_indep_of_exists_omega hE hi
  have hf : FactorsThru (fun ω (a : Fin (n + 1)) => zModDefOmega (p ^ n) (toInt (c.X a)) ω) (coordsOn I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [zModDefOmega, toInt, PosPath.X, coordOf, coordsOn] at h ⊢
    rw [h]
  have h10 : IsUniform (fun ω a => E' ω a + zModDefOmega (p ^ n) (toInt (c.X a)) ω) := (NSLam.shift x3 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + zModDefOmega (p ^ n) (toInt (c.X a)) ω) (coordsOn I) := (NSLam.shift x3 hi' hf).2
  have s0 : eqCastSuccAdd E' i 0 = E := by
    funext ω a
    simp [eqCastSuccAdd, h9]
  have h11 : eqCastSuccAdd (fun ω a => E' ω a + zModDefOmega (p ^ n) (toInt (c.X a)) ω) i 0 =
      fun ω a => E ω a + zModDefOmega (p ^ n) (toInt (c.X a)) ω := by
    funext ω a
    simp [eqCastSuccAdd, h9]
  have ht : 0 < t := by linarith [hN.entropy.2.1]
  have one := f3 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h6 x3 hi' label
  have two := f3 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h6 h10 hi'' label
  rw [s0] at one
  rw [h11] at two
  have subLe := dist_eqGt_le_sum_dist p h8
    (fun a => eqGt11 L n (eqCastSuccAdd (fun ω a => E' ω a + zModDefOmega (p ^ n) (toInt (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => eqGt11 L n (eqCastSuccAdd E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    f4 L c i (v a) hN hP hq x2 hI hu hA (fn94 a) x3 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have h14 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • eqGt5 p (fun a => (v a : ℤ)) (fun a =>
        eqGt11 L n (eqCastSuccAdd (fun ω a => E' ω a + zModDefOmega (p ^ n) (toInt (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • eqGt5 p (fun a => (v a : ℤ)) (fun a =>
        eqGt11 L n (eqCastSuccAdd E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h14]
    exact subLe.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.entropy.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end Arithmetic2.E.NSIsUniformP
