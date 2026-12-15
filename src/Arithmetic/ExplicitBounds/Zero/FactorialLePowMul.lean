import Arithmetic.ExplicitBounds.Zero.ExistsMvMulEqGt
import Arithmetic.ExplicitBounds.NSDominates.FieldNumber

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open Fintype (card)

private theorem add_le_pow_max {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem le_pow {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem mul_le_pow_add2 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem pow_le_pow_mul {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem le_pow6 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem le_pow2 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem factorial_le_pow_mul {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (le_pow6 hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem le46 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem lt8 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) : x < G x :=
  le46 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem mul_add_mul_one_add_mul_add {a z d k b a' κ E m n2 c₀ N₂ Gg n3 x4 W₀ x2 T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (h6 : n2 ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (h14 : Gg ≤ z) (h8 : n3 ≤ z)
    (hGX : x4 ≤ z) (h9 : W₀ = κ * k + n2 + 2) (h10 : x2 = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * x2 + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (h11 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * n3 + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * x2 + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (n2 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * x4) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have h15 : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => le_pow2 hy1 h hij
  have x5 := h15 d (by omega)
  have x6 := h15 k (by omega)
  have x7 := h15 (k + 1) (by omega)
  have hbz := h15 b (by omega)
  have x8 := h15 a' (by omega)
  have x9 := h15 κ (by omega)
  have x10 := h15 E (by omega)
  have x11 := h15 m (by omega)
  have x12 := h15 n2 (by omega)
  have x13 := h15 c₀ (by omega)
  have x14 := h15 N₂ (by omega)
  have x15 := h15 Gg (by omega)
  have x16 := h15 n3 (by omega)
  have x17 := h15 x4 (by omega)
  have x18 := h15 2 (by omega)
  have x19 := h15 4 (by omega)
  have x20 := h15 8 (by omega)
  have x21 := h15 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (mul_le_pow_add2 x9 x6) 2 (by norm_num)
    have h2 := up x12 2 (by norm_num)
    have h3 := up x18 2 (by norm_num)
    exact le_pow hy 2 (by omega) (by rw [h9]; linarith)
  have hP : x2 ≤ (z + 2) ^ 5 := by
    have h1 := up (mul_le_pow_add2 x15 x7) 2 (by norm_num)
    have h2 := up (mul_le_pow_add2 x18 x5) 2 (by norm_num)
    exact le_pow hy 2 (by omega) (by rw [h10]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := le_pow hy 1 (by omega) (by linarith)
  have h16 : T ≤ (z + 2) ^ 12 := by
    have h1 := up x6 9 (by norm_num)
    have h2 := up (mul_le_pow_add2 hbz x6) 9 (by norm_num)
    have h3 := up (mul_le_pow_add2 hD1 hP) 9 (by norm_num)
    have h4 := up (mul_le_pow_add2 x18 hW) 9 (by norm_num)
    exact le_pow hy 9 (by omega) (by rw [hT]; linarith)
  have h17 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (mul_le_pow_add2 x13 h16) 13 (by norm_num)
    have h2 := up x21 13 (by norm_num)
    have h3 := up (mul_le_pow_add2 x8 hW) 13 (by norm_num)
    have h4 := up (mul_le_pow_add2 (mul_le_pow_add2 x5 x8) hW) 13 (by norm_num)
    exact le_pow hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (mul_le_pow_add2 (mul_le_pow_add2 x19 hW) x5) 7 (by norm_num)
    have h2 := up x21 7 (by norm_num)
    exact le_pow hy 7 (by omega) (by linarith)
  have h18 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [h11]
    exact up (mul_le_pow_add2 (mul_le_pow_add2 (mul_le_pow_add2 x19 x5) h17) (pow_le_pow_mul hV a))
      _ (by omega)
  have h19 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up x5 (18 + 10 * a) (by omega)
    have h3 := up x18 (18 + 10 * a) (by omega)
    exact le_pow hy (18 + 10 * a) (by omega) (by linarith)
  have h20 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up x6 12 (by norm_num)
    have h2 := up x18 12 (by norm_num)
    exact le_pow hy 12 (by omega) (by linarith)
  have h22 : k + d * (2 * x2 + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have h24 : 2 * x2 + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (mul_le_pow_add2 x18 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (mul_le_pow_add2 x11 hW) 6 (by norm_num)
      have h4 := up x21 6 (by norm_num)
      exact le_pow hy 6 (by omega) (by linarith)
    have h1 := up (mul_le_pow_add2 x5 h24) 13 (by norm_num)
    have h2 := up x6 13 (by norm_num)
    have h3 := up (mul_le_pow_add2 x11 x11) 13 (by norm_num)
    exact le_pow hy 13 (by omega) (by linarith)
  have h25 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (mul_le_pow_add2 h19 x16) (22 + 10 * a) (by omega)
    have h2 := up h20 (22 + 10 * a) (by omega)
    have h3 := up h19 (22 + 10 * a) (by omega)
    have h4 := up x14 (22 + 10 * a) (by omega)
    have h5 := up h22 (22 + 10 * a) (by omega)
    exact le_pow hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (h15 3 (by omega)) (25 + 10 * a) (by omega)
    exact le_pow hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (mul_le_pow_add2 hM3 x17) (29 + 10 * a) (by omega)
  have h2 := up x19 (29 + 10 * a) (by omega)
  have h3 := up x21 (29 + 10 * a) (by omega)
  have h4 := up (h15 (n2 + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (mul_le_pow_add2 (mul_le_pow_add2 x20 x10) (pow_le_pow_mul x5 2))
    (29 + 10 * a) (by omega)
  have x3 := up (h15 (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (h15 3 (by omega)) (29 + 10 * a) (by omega)
  exact le_pow hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem predImp11 : PredImpAdd := by
  intro a G G' h14 h15 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ x4 hn hsize hden hnum hr₁
  classical
  have hF : MonotoneAndAddPow a G := h14.1
  have hlt : ∀ x, x < G x := lt8 hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h16
  have h17 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h16, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) with hm
  have h18 : m ≤ (κ + 1) ^ Fintype.card σ := NSAddCardAdd.NSImpDivDegree.card_imp_div_degree σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have h19 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set n2 : ℕ := G (d + m) with h6
  have h20 : (short d (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)).choose ≤ n2 :=
    (short d (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + n2 + 2 with h9
  set x2 : ℕ := G g * (k + 1) + 2 * d with h10
  set T : ℕ := k + b * k + (d + 1 + E) * x2 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have h22 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    NSAddCardAdd.NSImpDivDegree.add_mul_sum_mem A W₀ d (Q + 1) hr
  set x5 : ℕ := ∑ j ∈ Finset.range d, Γ j with h24
  set K₁ : ℕ := k + d * (2 * x2 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + x5) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + x5 + N₂ + K₁ with hk'
  have h25 : 0 < k' := by omega
  set ρ' := (wide d (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ))
    (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
        (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) n (d + 1) k' hn h25).choose with x6
  have x7 := (wide d (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ
      κ))
    (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
        (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) n (d + 1) k' hn h25).choose_spec.1
  set X : ℕ := d + Fintype.card (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β
      (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ) ×
        (NSAddCardAdd.NSImpDivDegree.ImpDivDegree σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (n2 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have h26 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have h27 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have h28 : Fintype.card σ ≤ a := by omega
    have h29 : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have h30 : m ≤ (g + 2) ^ a := h18.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h28))
    have hm1 : m ≤ G g := le46 hF h30 (h27 _ (by omega))
    have hdm : d + m ≤ G g :=
      le46 hF (add_le_pow_max (by omega) (hda.trans (le_pow6 (by omega) a)) h30)
        (h27 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      le46 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (h27 _ (by omega))
    have h33 : n2 ≤ G (G g) := hmono hdm
    have h34 : c₀ ≤ G (G g) := h19.trans (hmono hy0)
    have h8 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have h35 : N₂ ≤ G (G g) :=
      hmono (le46 hF (c := 1) (by rw [pow_one]; omega) (h27 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine le46 hF (Z := G g) (c := 3) ?_ (h27 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have h36 : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, h36, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have h37 : 100 ≤ z := le46 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (h27 _ (by omega))
    obtain ⟨S₀, h11⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * x2 + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, h38⟩ : ∃ e, e = 4 + 1 + (n2 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have h39 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [h38]
      exact mul_add_mul_one_add_mul_add h37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX h9 h10 hT hA h11 hM
    have EqOneAndEqOne : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (h14.2 g)
    have hfin : e₃ + 3 ≤ G' g := (le46 hF h39 (h27 _ (by omega))).trans EqOneAndEqOne
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have h40 : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have h24 : x5 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have h41 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc x5 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => h41 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, h11]
            ring
    have he₁ : x5 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := h24.trans (mul_le_pow_add2 (le_pow6 hB S₀) (pow_le_pow_mul h40 (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact le_pow2 hB1 (add_le_pow_max hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (h15 (d + g + n + k + b + a' + κ + E) x5).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * x2 + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * x2 + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * x2 + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (mul_le_pow_add2 (le_pow6 hB _) (factorial_le_pow_mul hB m))
    have h42 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := le_pow2 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := le_pow2 (j := M) hB1 (le_pow6 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := le_pow2 hB1 he₁ hM2
      have h4 := le_pow2 (j := M) hB1 (le_pow6 hB N₂) (by rw [hM]; omega)
      have h5 := le_pow2 (j := M) hB1 hK (by rw [hM]; omega)
      have x3 := le_pow2 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact le_pow hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, x3])
    have h43 : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := le_pow2 (j := e₃) hB1 (mul_le_pow_add2 (mul_le_pow_add2 (le_pow6 hB 4) h40)
        (le_pow6 hB (n2 + 1))) (by rw [h38]; omega)
      have h2 := le_pow2 (j := e₃) hB1 (le_pow6 hB (8 * E * d ^ 2 + 1))
        (by rw [h38]; omega)
      have h3 := le_pow2 (j := e₃) hB1 (mul_le_pow_add2 (le_pow6 hB (N₂ + 1))
        (pow_le_pow_mul h42 (G X))) (by rw [h38]; omega)
      exact le_pow hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact h43.trans (Nat.pow_le_pow_right hB1 hfin)
  have h44 : 0 < R := by rw [hR]; positivity
  have h45 : (0 : ℝ) < R := Nat.cast_pos.mpr h44
  have h46 : (R : ℝ) = 4 * (Q + 1) * (n2 + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have h47 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have h48 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le x7) (pow_nonneg h47 _)
  set ρ : ℝ := 1 / R with hρ
  have h49 : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr h45
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (n2 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h50 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg h47 _)
  have h51 : ρ ≤ 1 := by
    rw [hρ, div_le_one h45, h46]
    linarith
  have h52 : ρ ≤ r / (4 * (n2 + 1)) := by
    rw [hρ, div_le_div_iff₀ h45 (by positivity), one_mul]
    have h53 : (4 * (Q + 1) * (n2 + 1) : ℝ) ≤ R := by rw [h46]; linarith
    have h1 : r * (4 * (Q + 1) * (n2 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h53 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (n2 + 1))
    linarith
  have h54 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h46]
    linarith
  have h55 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h45 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [h46]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h48.le
    have h3 := mul_le_mul_of_nonneg_left x7 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, existsMv_mul_eq_gt NSDominates.FieldCharImpAlgOfSize.fieldNumber20 hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h20
    h9 h10 hT hA h22 hK₁ le_rfl h25 h49 h51 h52 h54 h55⟩
  rw [hρ, mul_one_div, le_div_iff₀ h45, one_mul]
  exact_mod_cast h26

end ExplicitBounds2.NS393.Zero4
