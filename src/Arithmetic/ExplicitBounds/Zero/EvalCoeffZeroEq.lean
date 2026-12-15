import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime2
import Arithmetic.ExplicitBounds.NSCommRingFin.SumMemWtLE

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem ltCoeff2 (hL : NSCommRingFin.FactPrimeField17) {c c' : ℝ} {a : WittVector p S} (h :
    NSCommRingFin.LtCoeffMem p K n x c a)
    (hc : c ≤ c') : NSCommRingFin.LtCoeffMem p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem ltCoeff3 (hL : NSCommRingFin.FactPrimeField17) {c c' : ℕ} {a : WittVector p S}
    (h : NSCommRingFin.LtCoeffMem p K n x c a)
    (hc : c ≤ c') : NSCommRingFin.LtCoeffMem p K n x c' a :=
  ltCoeff2 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem ltCoeff_zero2 (c : ℝ) : NSCommRingFin.LtCoeffMem p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem ltCoeff_one2 (hL : NSCommRingFin.FactPrimeField17) (l : η) : NSCommRingFin.LtCoeffMem p K n x
    ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem ltCoeff_wittVector (hL : NSCommRingFin.FactPrimeField17) (c : ℕ) (m : ℤ) :
    NSCommRingFin.LtCoeffMem p K n x c (m : WittVector p S) :=
  ltCoeff2 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem ltCoeff_add (hL : NSCommRingFin.FactPrimeField17) {c : ℕ} {a b : WittVector p S} (ha :
    NSCommRingFin.LtCoeffMem p K n x c a)
    (hb : NSCommRingFin.LtCoeffMem p K n x c b) : NSCommRingFin.LtCoeffMem p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem ltCoeff_sub (hL : NSCommRingFin.FactPrimeField17) {c : ℕ} {a : WittVector p S} (ha :
    NSCommRingFin.LtCoeffMem p K n x c a) :
    NSCommRingFin.LtCoeffMem p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem ltCoeff_add_mul (hL : NSCommRingFin.FactPrimeField17) {c c' : ℕ} {a b : WittVector p S}
    (ha : NSCommRingFin.LtCoeffMem p K n x c a)
    (hb : NSCommRingFin.LtCoeffMem p K n x c' b) : NSCommRingFin.LtCoeffMem p K n x (c + c' : ℕ) (a *
        b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem ltCoeff_sum_mem3 (hL : NSCommRingFin.FactPrimeField17) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, NSCommRingFin.LtCoeffMem p K n x c (f i)) : NSCommRingFin.LtCoeffMem p K n x c (∑ i ∈
        s, f i) :=
  Finset.sum_induction f (NSCommRingFin.LtCoeffMem p K n x c)
      (fun _ _ => ltCoeff_add hL) (ltCoeff_zero2 _) h

private theorem ltCoeff_mul_pow (hL : NSCommRingFin.FactPrimeField17) {c : ℕ} {a : WittVector p S} (ha :
    NSCommRingFin.LtCoeffMem p K n x c a)
    (m : ℕ) :
    NSCommRingFin.LtCoeffMem p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using ltCoeff_wittVector hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact ltCoeff_add_mul hL ih ha

private theorem ltCoeff_add_one_mul (hL : NSCommRingFin.FactPrimeField17) {c D : ℕ} (q : (WittVector p S)[X]) (θ :
    WittVector p S)
    (hq : ∀ m, NSCommRingFin.LtCoeffMem p K n x c (q.coeff m)) (hθ : NSCommRingFin.LtCoeffMem p K n x c
        θ) (hD : q.natDegree ≤ D) :
    NSCommRingFin.LtCoeffMem p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine ltCoeff_sum_mem3 hL _ _ fun m hm => ltCoeff3 hL
      (ltCoeff_add_mul hL (hq m) (ltCoeff_mul_pow hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem ltCoeff_teichmuller_coeff_zero2 {c : ℝ} {a : WittVector p S} (h : NSCommRingFin.LtCoeffMem p K n x
    c a) :
    NSCommRingFin.LtCoeffMem p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem constantCoeff_eq_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem pow_coeff_zero_eq_coeff_zero_pow {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← constantCoeff_eq_coeff_zero, map_pow, constantCoeff_eq_coeff_zero]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev fn264 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_eq_coeff3 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem eq254 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_eq_coeff3, coeff_eq_coeff3, h]

private theorem proj_eq (i : Fin N) (a : WittVector p Ω) : proj i (fn264 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_eq_gt_coeff (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_map_eval_eq (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map fn264).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (fn264 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (proj_eq i)
  rw [this, Polynomial.map_id]

private theorem eval_coeff_zero_eq (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← constantCoeff_eq_coeff_zero a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← constantCoeff_eq_coeff_zero b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem sum_fin_add_one_mul_pow {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), fn264 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← constantCoeff_eq_coeff_zero, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, constantCoeff_eq_coeff_zero, constantCoeff_eq_coeff_zero,
      WittVector.map_coeff]
  rfl

end Roots

private theorem sum_fin_add_one_mul_inv_pow {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

section Bounds

private theorem add_pow_le4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem add_le4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (add_pow_le4 hG x)

private theorem le_pow3 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (add_le4 hG _))

private theorem mul_add_one_add {a : ℕ} {G G' : ℕ → ℕ} (hS : Pred28 a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := add_pow_le4 hG
  have hx := add_le4 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have x2 := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have x2 := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h6 : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (le_pow3 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h6.trans (hG' b))

end Bounds

theorem predImp6 : PredImpLeImpImpLeImp := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, x2, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, x3, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), mul_add_one_add hS x2 x3,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK x4 η ζ Ω x5 x6 x ε Z b R hw hx eqGt5 x7
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h6 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, fn94⟩ : ∃ v : Fin N → Ω, v = fun i => (NSCommRingFin.derivativeProdSub ε i).coeff 0 := ⟨_, rfl⟩
  have h8 : ∀ i, v i = d i * e i := fun i => by
    simp only [fn94, hd, he, NSCommRingFin.derivativeProdSub, ← hg, WittVector.mul_coeff_zero]
  have h9 : ∀ i, v i ≠ 0 := fun i => by rw [fn94]; exact hw i
  have h10 : ∀ i, d i ≠ 0 := fun i => by
    have h := h9 i; rw [h8 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := h9 i; rw [h8 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, h11⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h11]; exact mul_inv_cancel₀ (h9 i)
  have h14 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, NSCommRingFin.LtCoeffMem p K n F ((1 : ℕ) : ℝ) (fn264 (x l))) →
        ∀ m, NSCommRingFin.LtCoeffMem p K n F ((1 : ℕ) : ℝ) ((g.map fn264).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [h6] at h
      rw [hm, h1, map_one]
      simpa using ltCoeff_wittVector (K := K)   (n := n) (x := F) NSCommRingFin.factPrime114 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (h6 ▸ hm), map_zero]; exact ltCoeff_zero2 _
  have h15 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, NSCommRingFin.LtCoeffMem p K n F ((1 : ℕ) : ℝ) (fn264 (x l))) →
        ∀ m, NSCommRingFin.LtCoeffMem p K n F ((1 : ℕ) : ℝ) (((derivative g).map fn264).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : NSCommRingFin.LtCoeffMem p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) :=
        by
      simpa using ltCoeff_wittVector (K := K) (n := n) (x := F) NSCommRingFin.factPrime114 0 (m + 1)
    simpa using ltCoeff_add_mul NSCommRingFin.factPrime114 (h14 F hF (m + 1)) h1
  have h16 : (g.map (fn264 (N := N))).natDegree ≤ N := natDegree_map_le.trans h6.le
  have h17 : ((derivative g).map (fn264 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h6]; exact Nat.sub_le N 1))
  have h18 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      NSCommRingFin.LtCoeffMem p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, NSCommRingFin.LtCoeffMem p K n F ((1 : ℕ) : ℝ) (fn264 (x l))) →
          NSCommRingFin.LtCoeffMem p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map fn264).eval (WittVector.teichmuller p e)) :=
    fun F x8 hF => ltCoeff_add_one_mul NSCommRingFin.factPrime114 _ _ (h15 F hF) x8 h17
  have h19 : (((derivative g).map fn264).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeff_eq_coeff3, proj_map_eval_eq]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact eval_coeff_zero_eq _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map fn264).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h19, WittVector.teichmuller_coeff_zero]
    funext i; exact (h8 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => fn264 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have l2 : NSCommRingFin.LtCoeffMem p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      ltCoeff_one2 NSCommRingFin.factPrime114 none
  have h20 : ∀ l, NSCommRingFin.LtCoeffMem p K n F₁ ((1 : ℕ) : ℝ) (fn264 (x l)) :=
      fun l => ltCoeff_one2 NSCommRingFin.factPrime114 (some l)
  have l3 : NSCommRingFin.LtCoeffMem p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) :=
      ltCoeff_one2 NSCommRingFin.factPrime114 none
  have l4 : NSCommRingFin.LtCoeffMem p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      ltCoeff_one2 NSCommRingFin.factPrime114 (some none)
  have h22 : ∀ l, NSCommRingFin.LtCoeffMem p K n F₂ ((1 : ℕ) : ℝ) (fn264 (x l)) :=
      fun l => ltCoeff_one2 NSCommRingFin.factPrime114 (some (some l))
  have hv₁ : NSCommRingFin.LtCoeffMem p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ltCoeff_teichmuller_coeff_zero2 (ltCoeff_add_mul NSCommRingFin.factPrime114 (h18 F₁ l2 h20) l2)
    rw [hΛ] at h
    exact ltCoeff3 NSCommRingFin.factPrime114 h (by omega)
  set x9 := ((derivative g).map fn264).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with h24
  have hI : NSCommRingFin.LtCoeffMem p K n F₂ ((N + 2 : ℕ) : ℝ) x9 :=
    ltCoeff3 NSCommRingFin.factPrime114 (ltCoeff_add_mul NSCommRingFin.factPrime114 (h18 F₂ l4 h22)
        l3) (by omega)
  have hI0 : x9.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h24, WittVector.mul_coeff_zero, h19, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h11]
    rw [h8 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (h10 i), one_mul]
  set x10 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h25
  have hε0 : x10.coeff 0 = e := by rw [h25, WittVector.coeff_mk, he]
  have h26 : (((derivative g).map fn264).eval x10).coeff 0 = d := funext fun i => by
    rw [coeff_eq_coeff3, proj_map_eval_eq, h25, proj_eq_gt_coeff, hd]
  have l5 : NSCommRingFin.LtCoeffMem p K n F₂ c₂ x10 := by
    refine hc₂ p K _ _ F₂ (g.map fn264) x10 (e * u₀) h16
      (fun m => ltCoeff3 NSCommRingFin.factPrime114 (h14 F₂ h22 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq254 fun i => ?_
      rw [proj_map_eval_eq, h25, proj_eq_gt_coeff, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h26]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h11]
      rw [h8 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (h10 i)]
    · rw [hε0]; exact ltCoeff3 NSCommRingFin.factPrime114 l4 (by norm_num)
    · rw [map_mul]; exact ltCoeff3 NSCommRingFin.factPrime114
          (ltCoeff_add_mul NSCommRingFin.factPrime114 l4 l3) (by norm_num)
  set x11 : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with h27
  have h28 : ∀ w, (∑ j : Fin (M + 1), fn264 (x (b w j)) * x9 ^ (j : ℕ)).coeff 0 = (x11 w).coeff 0 :=
      fun w => by
    funext i
    rw [sum_fin_add_one_mul_pow, hI0]
    simp only [h27, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (eqGt5 i w)
    simp only [map_mul, map_pow, map_sum, constantCoeff_eq_coeff_zero] at hz
    exact sum_fin_add_one_mul_inv_pow _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, NSCommRingFin.LtCoeffMem p K n F₂ c₄ (x11 w) := fun w => by
    have hA : NSCommRingFin.LtCoeffMem p K n F₂ (M * c₂ : ℕ) (x10 ^ M) := ltCoeff_mul_pow
        NSCommRingFin.factPrime114 l5 M
    have hB : NSCommRingFin.LtCoeffMem p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), fn264 (x (b w j)) * x10 ^ (M - j))) :=
      ltCoeff_sub NSCommRingFin.factPrime114 (ltCoeff_sum_mem3 NSCommRingFin.factPrime114 _ _
          fun j _ => ltCoeff3 NSCommRingFin.factPrime114
        (ltCoeff_add_mul NSCommRingFin.factPrime114 (h22 _) (ltCoeff_mul_pow NSCommRingFin.factPrime114 l5 (M -
            j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : NSCommRingFin.LtCoeffMem p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), fn264 (x (b w j)) * x9 ^ (j : ℕ)) :=
      ltCoeff_sum_mem3 NSCommRingFin.factPrime114 _ _ fun j _ => ltCoeff3 NSCommRingFin.factPrime114
        (ltCoeff_add_mul NSCommRingFin.factPrime114 (h22 _) (ltCoeff_mul_pow NSCommRingFin.factPrime114 hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (x10 ^ M) * X + C
        (-(∑ j : Fin (M + 1), fn264 (x (b w j)) * x10 ^ (M - j))))
      (x11 w) ((x9 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine ltCoeff_add NSCommRingFin.factPrime114 ?_ ?_
      · split_ifs
        · exact ltCoeff3 NSCommRingFin.factPrime114 hA ((Nat.le_add_left _ 1).trans
            (Nat.le_add_right _ _))
        · exact ltCoeff_zero2 _
      · split_ifs
        · exact ltCoeff3 NSCommRingFin.factPrime114 hB (Nat.le_add_right _ _)
        · exact ltCoeff_zero2 _
    · refine eq254 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h25, h27, proj_eq_gt_coeff,
          proj_eq]
      rw [eqGt5 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [pow_coeff_zero_eq_coeff_zero_pow, pow_coeff_zero_eq_coeff_zero_pow, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h28 w]
      exact ltCoeff3 NSCommRingFin.factPrime114 (ltCoeff_teichmuller_coeff_zero2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact ltCoeff3 NSCommRingFin.factPrime114 (ltCoeff_teichmuller_coeff_zero2 (ltCoeff_mul_pow
        NSCommRingFin.factPrime114 hI M))
          (Nat.le_add_left _ _)
  have h29 : ev K (fun _ : ζ => n) x11 R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ x11 R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem :
      (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ NSCommRingFin.wtLEEqGt p K n F₂
          ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (NSCommRingFin.factPrime114 p K n _ _ F₂).2.2.2.2.2.2.2 ζ x11 c₄ k hZc
        (Submodule.mem_map_of_mem x7)
    rw [AlgHom.toLinearMap_apply, h29] at h
    exact (NSCommRingFin.factPrime114 p K n _ _ F₂).1 (by push_cast; linarith) h
  have x12 := NSCommRingFin.factPrime36 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have h30 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, constantCoeff_eq_coeff_zero]
  have hfin := NSCommRingFin.sum_mem_wtLE2 x e hn h30 x12
  have key : ∑ i, (NSCommRingFin.derivativeProdSub ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i)
      R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, pow_coeff_zero_eq_coeff_zero_pow, fn94]
  rw [key]
  exact hfin

end ExplicitBounds2.NS393.Zero4
