import Arithmetic.ExplicitBounds.SubspaceTheorem.InclOfEqGtAdd
import Arithmetic.CoreLib.JetTheory.IsHomogeneousAndIsHomogeneousAdd
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSAbsZeroAdd
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem sum_mem_totalDegree_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem pow_mul_pow_sub_mul_mvPolynomial_totalDegree (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k :
      MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem mul_add_mul_mvPolynomial (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ
    K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;>
      simp

theorem totalDegree_le_mul_and (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous
    δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C
          M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1
            : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := NSAevalSubZero.isHomogeneous_and_isHomogeneous_add h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have h11 : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂
          k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h14 := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      h11] at h14
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * h14
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := mul_add_mul_mvPolynomial s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine sum_mem_totalDegree_le _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have h15 := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at h15
    have x2 := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ
        K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine sum_mem_totalDegree_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (pow_mul_pow_sub_mul_mvPolynomial_totalDegree s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine sum_mem_totalDegree_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (pow_mul_pow_sub_mul_mvPolynomial_totalDegree s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G -
        1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem mul_add_sum_mem (d arg48 : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * arg48 + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ absZeroEq d arg48 G (n + 1) := by
  induction n with
  | zero => simp [absZeroEq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ absZeroEq d arg48 G (n + 1) + arg48 + (d - 1) * G (n + 2)
    omega

theorem absZero_add_one_le2 (d arg48 : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    absZeroEq d arg48 G (a + 1) ≤ absZeroEq d arg48 G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ absZeroEq d arg48 G (b + 1) + arg48 + (d - 1) * G (b + 2)
    omega

theorem sum_fin_add_lt (d arg48 : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (arg48 + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ absZeroEq d arg48 G (n +
        1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact mul_add_sum_mem d arg48 G n

section fn90
variable {K : Type} [Field K] {d : ℕ}

def aevalZeroOne (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def onePowMulProdMem (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def leProdFin (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin
    d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then aevalZeroOne h i else onePowMulProdMem δ G i

def prodFin (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, leProdFin h δ G n i

theorem aevalZero_totalDegree_le (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (aevalZeroOne h i).totalDegree ≤ δ i := by
  have H : (aevalZeroOne h i).IsHomogeneous (1 * δ i) := by
    unfold aevalZeroOne
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem prod_mem_mvPolynomial_totalDegree_le {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem onePow_eq_totalDegree_le (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (onePowMulProdMem (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold onePowMulProdMem
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := prod_mem_mvPolynomial_totalDegree_le (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 :
        Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem leProd_totalDegree_le_add {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ →
    ℕ) {arg48 : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ arg48) (n : ℕ) (i : Fin d) :
    (leProdFin h δ G n i).totalDegree ≤ arg48 + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) +
        2) else 0 := by
  unfold leProdFin
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (aevalZero_totalDegree_le h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (onePow_eq_totalDegree_le δ G i).trans (by have := hδ i; omega)

theorem prodFin_totalDegree_le_absZero {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {arg48
    : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ arg48) {n : ℕ} (hn : n ≤ d) :
    (prodFin h δ G n).totalDegree ≤ absZeroEq d arg48 G (n + 1) := by
  unfold prodFin
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => leProd_totalDegree_le_add G hh hδ n i)).trans (sum_fin_add_lt
        d arg48 G hn)

theorem prodFin_eq_aevalZero_mul (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j :
    ℕ} (hj : j < d) :
    prodFin h δ G j = aevalZeroOne h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, leProdFin h δ G j i ∧
    prodFin h δ G (j + 1) = onePowMulProdMem δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, leProdFin h δ G j i := by
  constructor
  · rw [prodFin, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [leProdFin]
  · rw [prodFin, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [leProdFin]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have h11 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [leProdFin]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def oneDefFin (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def renameOneDefProdFin (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (oneDefFin a cc) (prodFin h δ G n)

theorem rename_oneDef_aevalZero_eq (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (oneDefFin a cc) (aevalZeroOne h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (oneDefFin a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [oneDefFin]
  exact DFunLike.congr_fun this (h i)

theorem rename_oneDef_onePow_eq (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (oneDefFin a cc) (onePowMulProdMem (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [onePowMulProdMem, oneDefFin, map_prod]

theorem renameOne_zero_eq_prod (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    renameOneDefProdFin a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold renameOneDefProdFin prodFin
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
      rw [leProdFin, if_pos (Nat.zero_le _), rename_oneDef_aevalZero_eq]

theorem renameOne_eq_prod_pow (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, renameOneDefProdFin a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have p3 : P 1 := ⟨0, by simp⟩
  have h11 : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have h14 : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul p3 fun i _ => hX i
  show P (renameOneDefProdFin a cc h δ G d)
  unfold renameOneDefProdFin prodFin
  rw [map_prod]
  refine Finset.prod_induction _ P hmul p3 fun i _ => ?_
  rw [leProdFin, if_neg (not_le.2 i.isLt), rename_oneDef_onePow_eq]
  exact hmul _ _ (h11 _ _ (hX i)) (h11 _ _ (h14 _))

theorem totalDegree_le_sub_one (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G :
    ℕ → ℕ) (M : K)
    {arg48 : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ arg48) {j : ℕ} (hj : j < d) :
    ∃ A B boolFinAbbrevAbbrev : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ absZeroEq d arg48 G (j + 1) + (G (j + 2) + arg48) ∧
      boolFinAbbrevAbbrev.totalDegree ≤ absZeroEq d arg48 G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + arg48) ∧
      C (M ^ G (j + 2)) * renameOneDefProdFin a cc h δ G (j + 1) = renameOneDefProdFin a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * boolFinAbbrevAbbrev := by
  obtain ⟨hF, h6⟩ := prodFin_eq_aevalZero_mul h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with x2
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := totalDegree_le_mul_and (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, leProdFin h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j +
      2) with hC'
  have h11 : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j
      + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (oneDefFin a cc) (onePowMulProdMem (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    rename_oneDef_onePow_eq a cc δ G i0
  have fn99 : C (M ^ G (j + 2)) * renameOneDefProdFin a cc h δ G (j + 1) = renameOneDefProdFin a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (oneDefFin a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (oneDefFin a cc) R * C'
          * Q₃) := by
    unfold renameOneDefProdFin
    rw [h6, hF, map_mul, map_mul, hM, rename_oneDef_aevalZero_eq]
    linear_combination (rename (oneDefFin a cc) R * C') * hE + (rename (oneDefFin a cc) R *
        Q₂) * h11
  have h14 : R.totalDegree ≤ absZeroEq d arg48 G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      leProd_totalDegree_le_add G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (sum_fin_add_lt d arg48 G
          hj.le)
  have x3 := (totalDegree_rename_le (oneDefFin a cc) R).trans h14
  have h15 : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := prod_mem_mvPolynomial_totalDegree_le (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (oneDefFin a cc) R * Q₂, rename (oneDefFin a cc) R * C' * Q₃, ?_,
      ?_, ?_, fn99⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (oneDefFin a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (oneDefFin a cc) R) C'
    omega

end fn90

theorem mul_inclOf_prod_pow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype
    ι] [Fintype κ]
    [DecidableEq ι] {d m k field13 arg48 kY : ℕ} {r : WittPt p (κ × Fin d) (Alg K fun _ : ι × Fin d => m + 1)}
    {field20 : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : Alg K fun _ : ι × Fin d => m + 1} {r3 : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d
        → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → field20 j = cc ∧ g j = G (j + 1) ∧
      r3 + max (τ a) (τ cc) * absZeroEq d arg48 G (j + 1) ≤ γ j)
    (h8 : kY + 4 * (absZeroEq d arg48 G (d + 1) + G (d + 1) + arg48 + 2) ≤ field13) (hk : 2 * field13 ≤ k)
    (hrel : ∀ i, inclOf p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ relSpan p K (m +
        1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ arg48)
    (h9 : Y ∈ wtLE p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (h10 : Y ∈ wtLE p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) r3)
    (h6 : Y * inclOf p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (nullEqFinEqFin p K d m k r field20 τ γ g 1 ⊔ relSpan p K (m + 1) k r) * wtLE p (fun _ : ι × Fin d => m +
          1) K 1 field13) :
    ∃ e : Fin d → ℕ, Y * inclOf p _ K (∏ i, X (cc, i) ^ e i) ∈ nullEqFinEqFin p K d m k r field20 τ γ g (d +
        1) := by
  obtain ⟨e, he⟩ := renameOne_eq_prod_pow (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have h11 : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have h14 : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (oneDefFin a cc v) ≤ max (τ
      a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [oneDefFin]
    · first | exact le_max_right _ _ | simp [oneDefFin]
  have h15 : ∀ n, 1 ≤ n → n ≤ d →
      Y * inclOf p _ K (renameOneDefProdFin a cc h δ G n) ∈ wtLE p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * inclOf p _ K (renameOneDefProdFin a cc h δ G n) ∈ wtLE p (fun _ : ι × Fin d => m + 1) K (fun x => τ
          x.1) (γ n) := by
    intro n h1 hn
    have hdn := prodFin_totalDegree_le_absZero G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := absZero_add_one_le2 d arg48 G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := inclOf_eq_gt_add2 (p := p) (m := m) (renameOneDefProdFin a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add h9 hb) ?_
      exact_mod_cast (show kY + absZeroEq d arg48 G (d + 1) ≤ k by omega)
    · have hb := inclOf_eq_gt_add_one_rename_mem (p := p) (m := m) (ω := fun x : ι × Fin d => τ
        x.1) h11 (oneDefFin a cc) h14 (prodFin h δ G n)
      refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add h10 hb) (le_trans ?_ hγ)
      have hc : ((prodFin h δ G n).totalDegree : ℝ) ≤ absZeroEq d arg48 G (n + 1) := by
          exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc h11]
  refine mem_null_add_one3 (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, inclOf p (fun _ : ι × Fin d => m + 1) K (X (field20 j, i))) ^ g j)
    (field13 := field13) (fun n => Y * inclOf p _ K (renameOneDefProdFin a cc h δ G n)) hd hk ?_ ?_ h15
  · show Y * inclOf p _ K (renameOneDefProdFin a cc h δ G 0) ∈ _
    rw [renameOne_zero_eq_prod]
    exact h6
  · intro j hj _
    obtain ⟨h16, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, boolFinAbbrevAbbrev, dA, x2, x3, fn99⟩ := totalDegree_le_sub_one a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ absZeroEq d arg48 G (j + 2) := by
      show _ ≤ absZeroEq d arg48 G (j + 1) + arg48 + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ absZeroEq d arg48 G (d + 1) :=
      hA1.trans (absZero_add_one_le2 d arg48 G (show j + 1 ≤ d by omega))
    have h17 : absZeroEq d arg48 G (j + 1) ≤ absZeroEq d arg48 G (d + 1) := absZero_add_one_le2 d arg48 G hj.le
    have hG : G (j + 2) ≤ absZeroEq d arg48 G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ field13 →
        inclOf p (fun _ : ι × Fin d => m + 1) K f ∈ wtLE p (fun _ : ι × Fin d => m + 1) K 1 (field13 : ℝ) :=
      fun f N hf hN => inclOf_eq_gt_add2 f (hf.trans hN)
    have h18 : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ field13 →
        Y * inclOf p (fun _ : ι × Fin d => m + 1) K f ∈ wtLE p (fun _ : ι × Fin d => m + 1) K 1 (field13 :
            ℝ) :=
      fun f N hf hN => mem_wtLE_dep3 (mul_mem_wtLE_dep_add h9 (inclOf_eq_gt_add2 f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * inclOf p _ K (renameOneDefProdFin a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, inclOf p (fun _ : ι × Fin d => m + 1) K (X (field20 (j + 1), i))) ^ g (j +
            1)} ⊔ relSpan p K (m + 1) k r ⊔
        Submodule.span K {Y * inclOf p _ K (renameOneDefProdFin a cc h δ G j)}) * wtLE p (fun _ : ι × Fin d => m
            + 1) K 1 (field13 : ℝ)
    rw [h16, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have h19 := congrArg (inclOf p (fun _ : ι × Fin d => m + 1) K) fn99
    simp only [map_add, map_mul, map_pow, map_prod, inclOf_eq] at h19
    have key : (M₀ ^ G (j + 2)) • (Y * inclOf p _ K (renameOneDefProdFin a cc h δ G (j + 1))) =
        Y * inclOf p _ K (renameOneDefProdFin a cc h δ G j) * inclOf p _ K A +
        (∏ i, inclOf p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * inclOf p _ K B) +
        inclOf p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * inclOf p _ K boolFinAbbrevAbbrev) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * h19
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (h18 B _ x2 (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (h18 boolFinAbbrevAbbrev _ x3 (by omega))

end ExplicitBounds2.SubspaceTheorem2.NSAbsZeroAdd

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib

theorem factPrime141 : FactPrimeFintypeDecidableEqField := by
  intro p _ ι κ _ _ _ d m k field13 arg48 kY r field20 τ γ g G a cc s₀ t₀ M₀ Y r3 h δ hd _ hM hτ hst h8 hk
      hrel hh h9 h10 h6
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  have hM' : ((M₀ : ℤ) : ModP.Fbar p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff
      (ModP.Fbar p) p M₀).1 e)
  exact NSAbsZeroAdd.mul_inclOf_prod_pow hd hM' hτ hst h8 hk hrel hh h9 h10 h6

end ExplicitBounds2.SubspaceTheorem2
