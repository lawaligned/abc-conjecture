module
public import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
public import Support.NSAux.NSFn.WeightMulSubEqWeight

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSStruct7
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem rename_eq_eq_gt_one {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : WittPt p (Fin d) S)
    (Q : Alg K (fun _ : Fin d => m + 1)) :
    NSAux32.ev K z (rename (fun v : VarT (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [NSAux32.ev, aeval_rename]
  rfl

theorem eq_eq9 {d : ℕ} {P : MvPolynomial (NSAux32.V d) K} (hP : P ∈ supported K {v : NSAux32.V d | v.2 ≤ m}) :
    ∃ Q : Alg K (fun _ : Fin d => m + 1), rename (fun v : VarT (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v fn94 => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP fn94
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem pow_mul_sub_add_mul_dvd_actOn {P : MvPolynomial (NSAux32.V 2) K} (hP : NSAux32.Struct26 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ NSAux32.ev K (NSAux32.actOn (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, h6, hunit, hdvd⟩ := NSAux32.sub_pow_dvd_of_exists_rFiltration (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact h6 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have h8 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h9 : ∀ a, NSAux32.LeCoeffMemMulPow Φ 0 m (W a) := fun a j _ => by rw [h8, zero_mul]; exact h6 _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have h10 : (fun i => W ((NSAux32.actOn (B' b) ![u ^ e * u', l] + ε) i)) = NSAux32.actOn (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + NSAux32.actOn B (fun i => W (ε i)) i) := by
    rw [NSAux32.actOn_add_eq_actOn_add_actOn, NSAux32.actOn_eq_actOn_mul, hB, NSAux32.actOn_one_matrix_eq2]
    funext i
    rw [Pi.add_apply, map_add, hW, NSAux32.map_ringHom_actOn_eq]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := NSAux32.NSFn6.fn68 (Z := W u) (S := ![W u', W l]) (η := NSAux32.actOn B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (h9 u) (by rw [h8, hu])
    (fun i => by fin_cases i <;> exact h9 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => NSAux32.LeCoeffMemMulPow.actOn hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← h10] at key
    have := NSAux32.eq_map_ringHom φ (NSAux32.actOn (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [h8, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (h6 c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mon dep) : ℕ := Finsupp.weight (fun v : VarT dep => p ^ v.1.2) I

theorem pow_mul_sub_add [Infinite k] {Q : Alg K (fun _ : Fin 2 => m + 1)}
    (hP : NSAux32.Struct26 B' m μ₁ μ₂ T (rename (fun v : VarT (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : Mon (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (NSAux32.actOn (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : WittPt p (Fin 2) k[X] := NSAux32.actOn (B' b) ![u ^ e * u', l] with hx
  set w : VarT (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (field42 p _ K Q)).coeff I := by
    rw [coeff_map, eq_field_dep_coeff]; rfl
  rw [hG]
  refine NSAux32.pow_sub_weight_dvd w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : WittPt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h6 : ∀ v : VarT (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := pow_mul_sub_add_mul_dvd_actOn hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [rename_eq_eq_gt_one, mul_mul x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [h6]

end CoreLib.JetTheory.Jet.NSStruct7
