import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2.V.EffectiveForm
open CoreLib.ModP (Fbar)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem wdeg_add_eq_wdeg_add_wdeg2 (ω : ι → ℝ) (a b : Mon dep) : wdeg p ω (a + b) = wdeg p ω a + wdeg p ω b
    := by
  simp [wdeg, map_add]

private theorem mem_wtLE_dep {ω : ι → ℝ} {x y : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K ω x) (h : x
    ≤ y) :
    Q ∈ wtLE p dep K ω y :=
  mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 hQ b hb).trans h

private theorem mul_mem_wtLE_dep {ω : ι → ℝ} {x y : ℝ} {P Q : Alg K dep} (hP : P ∈ wtLE p dep K ω x)
    (hQ : Q ∈ wtLE p dep K ω y) : P * Q ∈ wtLE p dep K ω (x + y) := by
  classical
  rw [mem_wtLE_dep_iff] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [wdeg_add_eq_wdeg_add_wdeg2]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem one_alg_mem_wtLE_zero (ω : ι → ℝ) : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  rw [mem_wtLE_dep_iff]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [wdeg]

private theorem pow_mem_wtLE {ω : ι → ℝ} {x : ℝ} {P : Alg K dep} (hP : P ∈ wtLE p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ wtLE p dep K ω (k * x) := by
  induction k with
  | zero => simpa using one_alg_mem_wtLE_zero ω
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_wtLE_dep ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem alg_dep_mem_wtLE (ω : ι → ℝ) (v : VarT dep) : (X v : Alg K dep) ∈ wtLE p dep K ω (ω v.1.1 *
    varWt p v) := by
  rw [mem_wtLE_dep_iff]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [wdeg, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem zero_le_wdeg_one (a : Mon dep) : 0 ≤ wdeg p (1 : ι → ℝ) a := by
  unfold wdeg
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, varWt]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem add_pow_le3 (hG : MonotoneAndAddPow a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = addPowAdd a x := rfl
    _ ≤ G x := hG.2 x

private theorem add_mul_le2 (hG : MonotoneAndAddPow a G) {u v z : ℕ} (hu : u ≤ z) (fn94 : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := add_pow_le3 hG z
  nlinarith [Nat.mul_le_mul hu fn94]

private theorem pow_le_pow3 (hG : MonotoneAndAddPow a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have h8 : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := add_pow_le3 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (h8 _ _)

private theorem le_pow_add_one (hG : MonotoneAndAddPow a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem memAeval_eq_gt {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (Fbar p)} (hc :
    MemAevalEq I c)
    (S : Type) [CommRing S] [Algebra (Fbar p) S] :
    MemAevalEq I fun g => WittVector.map (algebraMap (Fbar p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (Fbar p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section Sec59
variable {a : ℕ} {G : ℕ → ℕ}

private theorem add_pow_le6 (hG : MonotoneAndAddPow a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = addPowAdd a x := rfl
    _ ≤ G x := hG.2 x

private theorem le_pow13 (hG : MonotoneAndAddPow a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (pow_le_pow3 hG hij le_rfl)

private theorem add_le_pow (hG : MonotoneAndAddPow a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (fn94 : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := add_mul_le2 hG hu fn94
  rw [Function.iterate_succ_apply']
  omega

private theorem mul_le_pow_add_one (hG : MonotoneAndAddPow a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (fn94 : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := add_mul_le2 hG hu fn94
  rw [Function.iterate_succ_apply']
  omega

private theorem le_pow20 (hG : MonotoneAndAddPow a G) (i x : ℕ) : x ≤ G^[i] x :=
  pow_le_pow3 hG (Nat.zero_le i) le_rfl

end Sec59

section Sec38
variable {γ Φ : Type} {s : ℕ}

private theorem bounded2_2 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem natDegree5 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : NatDegreeLeAndBounded2Coeff g q) : NatDegreeLeAndBounded2Coeff g' q :=
  ⟨hq.1.trans h, fun k => bounded2_2 h (hq.2 k)⟩

private theorem andAnd3 [Fintype γ] [Fintype Φ] {𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : AndAnd g 𝓜 I) (h : g ≤ g') : AndAnd g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, bounded2_2 h hV.2.2.2.1, natDegree5 h hV.2.2.2.2.1,
    fun f => natDegree5 h (hV.2.2.2.2.2.1 f), fun β => bounded2_2 h (hV.2.2.2.2.2.2
        β)⟩

private theorem eval₂_castRingHom_totalDegree_le {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end Sec38

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : NSEq.MvPolynomialFinPolynomial γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : ImpOptionImp Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (Fbar p)}

private def zero6 {ι : Type} (hn : 0 < n) (l : ι) : VarT fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem zero_algEq_fbar_mem {ι : Type} (hn : 0 < n) (l : ι) :
    (X (zero6 hn l) : NSEq.AlgEqGt (Fbar p) n ι) ∈ wtLE p
        (fun _ : ι => n) (Fbar p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := alg_dep_mem_wtLE (p := p) (K := Fbar p) (1 : ι → ℝ) (zero6 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, varWt, zero6, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem pow_coeff_zero_eq_coeff_zero_pow2 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem existsMem2 {b D k k' : ℕ} {P : NSEq.AlgEqGt (Fbar p) n Φ} (hP :
    ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, fn94⟩ := hP f
  ⟨R, mem_wtLE_dep hR (by exact_mod_cast hk), fn94⟩

private theorem mul_pow_mul_sub {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem existsMem_add_mul_zero (hn : 0 < n) (hH : CommRingImpFin 𝓜 I) (hc :
    MemAevalEq I c) {b D
    k : ℕ}
    {P : NSEq.AlgEqGt (Fbar p) n Φ} (hP : ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (zero6 hn a₁) - X (zero6 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, x2⟩ := hP f
  have h8 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h9 : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r h8)
  let Z : Option Φ → NSEq.AlgEqGt (Fbar p) n (ζ ⊕ Option Φ) :=
      fun o => X (zero6 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => zero_algEq_fbar_mem (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mul_mem_wtLE_dep hR (mul_mem_wtLE_dep (pow_mem_wtLE (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (pow_mem_wtLE (hw none) (r * p ^ (n - 1) - i)))
    refine mem_wtLE_dep h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub h9]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u h6
    have hinv := (hH _ _ T Θ v (memAeval_eq_gt hc S) h6.1 h6.2.1 h6.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' h9).symm⟩
    rw [map_mul, map_pow, map_sub, x2 S T Θ v u h6, hN, Nat.add_sub_cancel_left]
    simp only [fn80, ImpOptionImp.mulOnePow, ImpOptionImp.elimOneEqGtElim, WittVector.mul_coeff_zero,
        pow_coeff_zero_eq_coeff_zero_pow2, Z,
      map_mul, map_pow, map_sub, eq_one_coeff_one]
    simp only [zero6, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact mul_pow_mul_sub _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def eval₂CastRingHomElim (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (c : γ → WittVector p (Fbar p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (Fbar p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem eval₂CastRingHomElim_totalDegree_le_totalDegree (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (c : γ → WittVector p (Fbar
    p)) (q : ℕ) :
    (eval₂CastRingHomElim 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  eval₂_castRingHom_totalDegree_le _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem fbar_fin_eq_gt (hn : 0 < n) {S : Type} [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (Fbar p)) :
    ev (Fbar p) (fun _ : Fin s => n) T (inclOf p (fun _ : Fin s => n) (Fbar p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (Fbar p) (fun _ : Fin s => n) T).comp (inclOf p (fun _ : Fin s => n) (Fbar p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, inclOf, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (genPt p (fun _ : Fin s => n) (Fbar p) l).coeff 0 = X (zero6 hn l) := by
      simp [genPt, hn, zero6]
    rw [hu, eq_one_coeff_one]
    rfl
  exact DFunLike.congr_fun this h

private theorem fbar_fin_eq_gt_inclOf_fin_eq (hn : 0 < n) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (c : γ → WittVector
    p (Fbar p)) {S
    : Type}
    [CommRing S] [Algebra (Fbar p) S] [CharP S p] (T : WittPt p (Fin s) S) :
    ev (Fbar p) (fun _ : Fin s => n) T (inclOf p (fun _ : Fin s => n) (Fbar p) (eval₂CastRingHomElim 𝓜 c (p ^ (n - 1))))
        =
      (field3
          (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [fbar_fin_eq_gt hn, eval₂CastRingHomElim]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (Fbar p) →ₐ[Fbar p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (field3 (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [field3, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [field3, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section Sec143
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : NSEq.MvPolynomialFinPolynomial γ s
    Φ Unit}
  {𝒞 : ImpOptionImp Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (Fbar p)}

omit [Fact p.Prime] in
private theorem wdeg_one_le_wdeg {J : Mon fun _ : Fin s => n}
    {q : (Mon fun _ : Fin s => n) × (Mon fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : wdeg p 1 q.1 ≤ wdeg p 1 J ∧ wdeg p 1 q.2 ≤ wdeg p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, wdeg_add_eq_wdeg_add_wdeg2]
  exact ⟨le_add_of_nonneg_right (zero_le_wdeg_one _), le_add_of_nonneg_left (zero_le_wdeg_one _)⟩

private theorem existsFin8 {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    NSEq.AlgEqGt (Fbar p) n (Fin
    s))
    (P : Y → NSEq.AlgEqGt (Fbar p) n Φ) (h : MvPolynomial (Fin s) (Fbar p)) (h0 : h ≠ 0) (h8
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ wtLE p _ _ 1 e) (hP : ∀ y, ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b D e (P y))
    (h9 : ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v
        →
      ev (Fbar p) _ T (inclOf p (fun _ : Fin s => n) _ h) = ∑ y, ev (Fbar p) _ T (A y) * ev (Fbar p) _ v (P
          y)) :
    ExistsFinImpFbarFin 𝓜 𝒞 p n c b D e := by
  let fn17 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (fn17.symm i), fun i => P (fn17.symm i), h, h0, h8,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v h6
  rw [h9 S T Θ v h6]
  exact (Equiv.sum_comp fn17.symm fun y => ev (Fbar p) _ T (A y) * ev (Fbar p) _ v (P y)).symm

end Sec143

theorem fintypeMv5 : FintypeMvImpPred := by
  intro x2 a G G' h8 hJC x3 hST x4 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := h8.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', x5⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := add_pow_le6 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have h9 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h10 : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have h11 : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := add_pow_le3 hG g
    have := le_pow13 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := add_le_pow hG hg2 h11
    have x6 := le_pow13 hG h (by norm_num : 2 + 1 ≤ 9)
    have := h8.2 g
    omega
  intro b p _ hp c hc x7
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have h14 : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := add_mul_le2 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have h15 : G (b * g + 2 * g) ≤ G^[2] (g + b) := le_pow_add_one hG hg₁
  have h16 : D' ≤ G^[2] (g + b) := h11.trans (pow_le_pow3 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := add_le_pow hG h15 h16
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (le_pow20 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (h8.2 _)
  obtain ⟨P, hPdeg, x8, x9⟩ := x2 γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc x7
  have h17 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, x10, P', x11, x12, x13⟩ :=
    x3 γ Φ s 𝓜 I n (b * g + 2 * g) (andAnd3 hV h17) hn (by omega) p c hc P hPdeg x8
  obtain ⟨e₁, he₁, x14⟩ := x4 s n (G (b * g + 2 * g)) (by omega) hn
  have h18 : e₁ ≤ G^[3] (g + b) := he₁.trans (le_pow_add_one hG h15)
  have hpe : e₁ < p := (hfin _ (le_pow13 hG h18 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, oneAddListHeight2_2, x15, x16, h19⟩ := x14 p hpe (Fbar p) N x12 x10
  obtain ⟨Δ, hΔ⟩ := x5 p c hc
  have h20 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := add_pow_le3 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, x17⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (andAnd3 hV h20) hn (by
      omega)
  choose! B x18 x19 using x17 p c hc
  have h22 : E ≤ G^[4] (g + b) := hE.trans (le_pow_add_one hG hg₂)
  have h24 : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let a4 : NSEq.AlgEqGt (Fbar p) n Φ := X (zero6 hn a₁) - X (zero6 hn a₂)
  by_cases hδ : eval₂CastRingHomElim 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v h6
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (Fbar p) S).injective p
    exfalso
    have hu : IsUnit ((field3
        (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (h6.1.map WittVector.constantCoeff).pow _
    rw [← fbar_fin_eq_gt_inclOf_fin_eq hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine existsFin8 (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * a4
          ^ (y.2.2 : ℕ))
    (h * eval₂CastRingHomElim 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero oneAddListHeight2_2 (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add x15 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((eval₂CastRingHomElim_totalDegree_le_totalDegree 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mul_le_pow_add_one hG h22 (hgx 4)
    have h9 := add_le_pow hG (le_pow13 hG h18 (by norm_num : 3 ≤ 5)) h5
    exact le_pow13 hG h9 (by norm_num)
  ·
    intro y
    have hq := wdeg_one_le_wdeg (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (h19 y.1).1)).1 _ P' x11
    refine mem_wtLE_dep (mul_mem_wtLE_dep (h19 y.1).2 (x18 _ hmem y.2.2)) ?_
    have h4 := le_pow_add_one hG hg₂
    have h5 := add_le_pow hG (le_pow13 hG h18 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (le_pow13 hG h5 (by norm_num))
  ·
    intro y
    have hq := wdeg_one_le_wdeg (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (h19 y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P x9
    have h2 := existsMem_add_mul_zero hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans h24)
    refine existsMem2 h2 (hfin _ ?_)
    have h3 := add_le_pow hG (le_pow13 hG hg₁ (by norm_num : 1 ≤ 2)) h16
    have h4 := add_le_pow hG h3 (hgx 3)
    exact le_pow13 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v h6
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (Fbar p) S).injective p
    have h25 : Θ.coeff 0 = ev (Fbar p) _ v a4 := by
      have hd := (hΘ (WittVector p S) _ T Θ v (memAeval_eq_gt hc S) h6.1 h6.2.1 h6.2.2).1
      rw [← hd, map_sub, eq_one_coeff_one, eq_one_coeff_one]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, fbar_fin_eq_gt_inclOf_fin_eq hn 𝓜 c T, x16, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (h19 i).1).2.2 N P P' x13 S T Θ v h6, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := wdeg_one_le_wdeg (p := p) q.2
    have h26 := x19 _ ((hΔ _ (hq.2.trans (h19 i).1)).1 _ P' x11) S T Θ v h6
    calc _ = ev (Fbar p) _ T (A i) * ev (Fbar p) _ v (Δ q.1.1 P) *
          ((field3
              (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (Fbar p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [h26, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, h25]
          ring

end ExplicitBounds2.NS393.Zero4
