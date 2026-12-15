import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module
open CoreLib.ModP (Fbar)

private theorem one_alg_mem_wtLE {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  classical
  rw [mem_wtLE_dep_iff]
  intro a ha
  rw [show (1 : Alg K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, wdeg, map_zero]

private theorem wtLE2 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K ω x) (h : x ≤ y) :
    Q ∈ wtLE p dep K ω y :=
  mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 hQ b hb).trans h

private theorem alg_mem_wtLE {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : VarT dep) :
    (X v : Alg K dep) ∈ wtLE p dep K 1 (varWt p v) := by
  classical
  rw [mem_wtLE_dep_iff]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [wdeg, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem prod_mem_pow_mem_wtLE_one {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → Alg K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ wtLE p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ wtLE p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_alg_mem_wtLE (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem bind₁_mem_wtLE_one {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {arg9 : κ → ℕ}
    {K : Type} [CommRing K] (φ : VarT dep → Alg K arg9) (hφ : ∀ w, φ w ∈ wtLE p arg9 K 1 (varWt p w))
    {γ : ℝ} {R : Alg K dep} (hR : R ∈ wtLE p dep K 1 γ) : bind₁ φ R ∈ wtLE p arg9 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (wtLE2 (prod_mem_pow_mem_wtLE_one _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (mem_wtLE_dep_iff.1 hR a ha)
  simp [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem eq_algebraMap {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : WittPt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem pow_sub_one_mul_pow_zero_add {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem sum_le6 {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def coordOf {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : VarT fun _ : ι => n := ⟨(i, j), h⟩

section Sec25
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem coordOf_zero_alg_eq {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (coordOf i 0 hn) : Alg K fun _ : ι => n) ∈
      wtLE p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : varWt p (coordOf i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [varWt, coordOf]
  rw [← e]
  exact alg_mem_wtLE _

omit [Fact p.Prime] in
private theorem eq_gt_coordOf_zero {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : WittPt p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (coordOf i 0 hn)) = (z i).coeff 0 := by
  rw [eq_one_coeff_one]
  rfl

private def fn146 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    Alg K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (coordOf l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem eq_gt_eq_eq {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : WittPt p κ S) :
    ev K _ z (fn146 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [fn146, map_sum, map_mul, map_prod, map_pow, eq_algebraMap, eq_gt_coordOf_zero]

private theorem pow_sub_one_mem {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    fn146 hn G ^ p ^ (n - 1) ∈ wtLE p (fun _ : κ => n) K 1 d := by
  have h1 : fn146 hn G ∈
      wtLE p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (wtLE2 (prod_mem_pow_mem_wtLE_one Finset.univ
      (fun l => X (coordOf l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordOf_zero_alg_eq hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le6 hG hα) (by positivity)
  refine wtLE2 (pow_mem_wtLE_dep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, pow_sub_one_mul_pow_zero_add hn, one_mul]

private def sumMemSupport4 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    Alg K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (coordOf (.inr (some l)) 0 hn) ^ α l) *
    X (coordOf (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem sumMem_eq_sum_mem_support_algebraMap_coeff {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : WittPt p (ζ ⊕ Option Φ) S) :
    ev K _ z (sumMemSupport4 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [sumMemSupport4, map_sum, map_mul, map_prod, map_pow, eq_algebraMap, eq_gt_coordOf_zero]

private theorem sumMem_eq_pow_sub {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    sumMemSupport4 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ wtLE p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : sumMemSupport4 (ζ := ζ) hn d G ∈
      wtLE p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sum_le6 hG hα
    have hP := prod_mem_pow_mem_wtLE_one (p := p) Finset.univ
      (fun l => (X (coordOf (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        Alg K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordOf_zero_alg_eq (p := p) hn _
    have hX := pow_mem_wtLE_dep (coordOf_zero_alg_eq (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have x2 := mul_mem_wtLE_dep_add hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (wtLE2 x2 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine wtLE2 (pow_mem_wtLE_dep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, pow_sub_one_mul_pow_zero_add hn, one_mul]

end Sec25

private theorem pow_mul_sum_mem {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sum_le6 hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def bind₁VarTEq {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : Alg K fun _ : ζ => n) :
    Alg K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : VarT (fun _ : ζ => n) => X (coordOf (.inl w.1.1) w.1.2 w.2)) R

private theorem bind₁VarTEq_eq_gt_inl {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : WittPt p (ζ ⊕ Option Φ) S) (R : Alg K fun _ : ζ => n) :
    ev K _ z (bind₁VarTEq (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem bind₁VarTEq_eq_mem_wtLE {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : Alg K fun _ : ζ => n} (hR : R ∈ wtLE p _ K 1 γ) :
    bind₁VarTEq (Φ := Φ) K R ∈ wtLE p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bind₁_mem_wtLE_one _ (fun w => ?_) hR
  have e : varWt p (coordOf (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = varWt p w := by
    simp only [varWt, coordOf]
  rw [← e]
  exact alg_mem_wtLE _

section Sec109
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : ImpOptionImp Φ η ψ ζ)

private def prodInrInl {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def inlOneMul {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * prodInrInl y μ.2

private def onePowMulInlPow {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  inlOneMul y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def elimEqGtOneElim {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (inlOneMul y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem prodInr_eq_prodInr_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (prodInrInl y e) = prodInrInl (fun l => φ (y l)) e := by
  simp only [prodInrInl, map_prod, map_mul, map_pow]

private theorem inlOne_eq_inlOne_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (inlOneMul y μ) = inlOneMul (fun l => φ (y l)) μ := by
  simp only [inlOneMul, map_mul, prodInr_eq_prodInr_eq]

private theorem onePow_eq_onePow_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (onePowMulInlPow 𝒞 b D y f) = onePowMulInlPow 𝒞 b D (fun l => φ (y l)) f := by
  simp only [onePowMulInlPow, map_mul, map_pow, inlOne_eq_inlOne_eq]

private theorem elimEq_eq_elimEq_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (elimEqGtOneElim 𝒞 inv y f i) = elimEqGtOneElim 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [elimEqGtOneElim, h, inlOne_eq_inlOne_eq]
  · simp [elimEqGtOneElim]
  · simp [elimEqGtOneElim]

private theorem prodInr_elim_eq_gt {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    prodInrInl (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem onePow_elim_eq_gt {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    onePowMulInlPow 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.mulOnePow b D v u f := by
  simp only [onePowMulInlPow, inlOneMul, prodInr_elim_eq_gt, Sum.elim_inl, ImpOptionImp.mulOnePow, ImpOptionImp.mul2,
    oneMulProd]

private theorem elimEq_elim_eq_gt {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    elimEqGtOneElim 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.elimOneEqGtElim inv v u f := by
  have hm : inlOneMul (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      oneMulProd v u :=
    funext fun μ => by simp only [inlOneMul, prodInr_elim_eq_gt, Sum.elim_inl, oneMulProd]
  funext i
  rcases i with i | o
  · simp only [elimEqGtOneElim, ImpOptionImp.elimOneEqGtElim, ImpOptionImp.fn22, Sum.elim_inl, hm]
  · simp only [elimEqGtOneElim, ImpOptionImp.elimOneEqGtElim, Sum.elim_inr, Sum.elim_inl]

end Sec109

private theorem memAeval_eq_gt {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : MemAevalEq I c) :
    MemAevalEq I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem coeff_zero_mul_inv {γ Φ : Type} {s : ℕ} {𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (Fbar p)} (hc : MemAevalEq I c) {S : Type} [CommRing S] [Algebra (Fbar
        p) S]
    {T : WittPt p (Fin s) S} {Θ : WittVector p S} {v : WittPt p Φ S} (h : Struct2 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (memAeval_eq_gt (WittVector.map (algebraMap (Fbar p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem pow_mul_pow_coeff {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeff_zero_eq_coeff {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem impFintype10 : ImpFintypeMvImp := by
  intro hComp x2 γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc h6
  classical
  obtain ⟨m, x3, hF, hA, isUniform_zero, x4, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : CommRingImpFin 𝓜 I := hV.1
  have h8 : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold FieldAlgebraFbarWittPtStruct at h6
  choose Q hQ using fun i => h6 (x3 i) (isUniform_zero i) (x4 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : NSEq.AlgEqGt (Fbar p) n Φ := ∑ j, fn146 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let h9 : ψ × Φ → Alg (Fbar p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, sumMemSupport4 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      bind₁VarTEq (Φ := Φ) (Fbar p) (R j f.1) ^ b
  have hPdeg : P ∈ wtLE p (fun _ : Φ => n) (Fbar p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => wtLE2 (mul_mem_wtLE_dep_add
      (pow_sub_one_mem hn (Γ j) (2 * g) (hrep j).2.2.1) (pow_mem_wtLE_dep (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have h10 : ∀ f, h9 f ∈
      wtLE p (fun _ : ζ ⊕ Option Φ => n) (Fbar p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => wtLE2 (mul_mem_wtLE_dep_add
      (sumMem_eq_pow_sub hn (2 * g) (Γ j) (hrep j).2.2.1)
      (pow_mem_wtLE_dep (bind₁VarTEq_eq_mem_wtLE (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have h11 : ∀ {S : Type} [CommRing S] [Algebra (Fbar p) S] (v : WittPt p Φ S), ev (Fbar p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (Fbar p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, eq_gt_eq_eq]
  have h14 : ∀ i, ev (Fbar p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (Fbar p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [h11, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow h8, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h15 : ∀ i, ev (Fbar p) _ (vr i) P ≠ 0 := fun i => by
    rw [h14]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have h16 : ∀ (Ω' : Type) [Field Ω'] [Algebra (Fbar p) Ω'] (v' : WittPt p Φ Ω') (i : Fin m)
      (χ : x3 i →ₐ[Fbar p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : x3 i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have f3 : FieldAlgebraFbar 𝓜 p n c P := by
    intro Ω' _ _ T' field60 v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' field60 v' hW hinj
    have hz : ev (Fbar p) (fun _ : Φ => n) (WittPt.map (χ : x3 i →+* Ω') (vr i)) = ev (Fbar p) _ v' :=
      eq152 fun l => h16 Ω' v' i χ hχ l
    rw [← hz, ← eq_map_ringHom]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : x3 i →+* Ω'))).2 (h15 i)
  let U := genPt p (fun _ : Φ ⊕ η ⊕ η => n) (Fbar p)
  let Diff : ψ × Φ → NSEq.AlgEqGt (Fbar p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (Fbar p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (onePowMulInlPow 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (Fbar p) _ (elimEqGtOneElim 𝒞 𝓜.inv U f) (h9 f)
  have h17 : ∀ f {S : Type} [CommRing S] [Algebra (Fbar p) S] (x : WittPt p (Φ ⊕ η ⊕ η) S),
      ev (Fbar p) _ x (Diff f) = ev (Fbar p) _ (fun l => x (.inl l)) P -
        (onePowMulInlPow 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (Fbar p) _ (elimEqGtOneElim 𝒞 𝓜.inv x f) (h9 f) := by
    intro f S _ _ x
    set φ := ev (Fbar p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : NSEq.AlgEqGt (Fbar p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) =
            WittVector.truncate n (x l) :=
      fun l => truncate_dep_map_dep (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := Fbar p) x l
    have h1 : φ (ev (Fbar p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (Fbar p) _ (fun l => x (.inl l)) P := by
      rw [eq_map_ringHom]
      exact DFunLike.congr_fun (eq152 fun l => hU (.inl l)) P
    have h2 : φ ((onePowMulInlPow 𝒞 b (2 * g) U f).coeff 0) = (onePowMulInlPow 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : NSEq.AlgEqGt (Fbar p) n (Φ ⊕ η ⊕ η) →+* S)
        (onePowMulInlPow 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, onePow_eq_onePow_eq]
      refine coeff_zero_eq_coeff hn ?_
      rw [onePow_eq_onePow_eq 𝒞 (WittVector.truncate n), onePow_eq_onePow_eq 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (Fbar p) _ (elimEqGtOneElim 𝒞 𝓜.inv U f) (h9 f)) =
        ev (Fbar p) _ (elimEqGtOneElim 𝒞 𝓜.inv x f) (h9 f) := by
      rw [eq_map_ringHom]
      refine DFunLike.congr_fun (eq152 fun i => ?_) (h9 f)
      change WittVector.truncate n (WittVector.map _ (elimEqGtOneElim 𝒞 𝓜.inv U f i)) = _
      rw [elimEq_eq_elimEq_eq, elimEq_eq_elimEq_eq 𝒞 (WittVector.truncate n),
        elimEq_eq_elimEq_eq 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, f3, fun f => ⟨h9 f, h10 f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (Fbar p) Ω'] T' field60 (v' : WittPt p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), Struct2 𝓜 p c T' field60 v' →
      Function.Injective (ev (Fbar p) (fun _ : Fin s => n) T') → ev (Fbar p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' field60 v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' field60 v' hW' hinj
    let _ : Algebra (x3 i) Ω' := (χ : x3 i →+* Ω').toAlgebra
    have : IsScalarTower (Fbar p) (x3 i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (Fbar p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (Fbar p) _ (Sum.elim (WittPt.map (algebraMap (x3 i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine eq152 fun l => ?_
      rcases l with l | l
      · exact (h16 Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, h17, sub_eq_zero, onePow_elim_eq_gt, elimEq_elim_eq_gt]
    simp only [Sum.elim_inl]
    have h18 : ∀ l, (WittPt.map (algebraMap (x3 i) Ω') (vr i) l).coeff 0 =
        algebraMap (x3 i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (WittPt.map (algebraMap (x3 i) Ω') (vr i) f.2).coeff 0 *
        (WittPt.map (algebraMap (x3 i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [h18, h18, ← map_mul, coeff_zero_mul_inv hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (WittPt.map (algebraMap (x3 i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (x3 i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [h18]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [h11, ImpOptionImp.mulOnePow, pow_mul_pow_coeff]
    simp only [h9, map_sum, map_mul, map_pow, sumMem_eq_sum_mem_support_algebraMap_coeff, bind₁VarTEq_eq_gt_inl, Finset.mul_sum,
      ImpOptionImp.elimOneEqGtElim, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      pow_mul_sum_mem (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (Fbar p) _ (WittPt.map (algebraMap (x3 j) Ω') (vr j)) (Q j) =
          algebraMap (x3 j) Ω' (ev (Fbar p) _ (vr j) (Q j)) :=
        (eq_map_ringHom (IsScalarTower.toAlgHom (Fbar p) (x3 j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', fn80]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow h8, zero_mul, zero_mul]
  have hz := x2 γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [h17, sub_eq_zero, onePow_elim_eq_gt, elimEq_elim_eq_gt] at hz
  simp only [Sum.elim_inl] at hz
  rw [fn80]
  exact hz

end ExplicitBounds2.NS393.Zero4
