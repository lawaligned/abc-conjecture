module

public import Arithmetic.CoreLib.Networks.SInfLe
import Arithmetic.CoreLib.NSAux.BasisUnivTheorem

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : ImpZeroImp P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (h6 : 0 < G)
include h6

set_option linter.unusedSectionVars false

private theorem sub_padicValRat_le_sInf {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ sInfAbsExists F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (existsFin3 h6 (Function.ne_iff.2 ⟨x, hx⟩) hr).sub_padicValRat_le h6 hx

private theorem sub_padicValRat_le_sInf_powerOf_div {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ sInfAbsExists F ℓ G (powerOf n S) y / n := by
  have hp : (powerOf n S fun v _ => x v) = S x ^ n := by simp [powerOf]
  have := sub_padicValRat_le_sInf (F := F) (ℓ := ℓ) (y := y) h6 (hp ▸ pow_ne_zero n hx : (powerOf n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem subadditive_eq_gt_sInf (h0 : S ≠ 0) : Subadditive fun n => sInfAbsExists F ℓ G (powerOf n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := existsFin3 (F := F) (ℓ := ℓ) (y := y) h6 (powerOf_ne_zero h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := existsFin3 (F := F) (ℓ := ℓ) (y := y) h6 (powerOf_ne_zero h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.tensorProd h6 hn).aux286 h6 (powerOf_add_powerOf S m n).1).sInf_le2 h6 (powerOf_ne_zero h0 _)]

private theorem tendsto_eq_gt_sInf (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => sInfAbsExists F ℓ G (powerOf n S) y / n) atTop (𝓝 (absExistsZero F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => sInfAbsExists F ℓ G (powerOf n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (sub_padicValRat_le_sInf_powerOf_div h6 hx hn)
  convert (subadditive_eq_gt_sInf h6 h0).tendsto_lim hb
  rw [absExistsZero, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem existsFin_powerOf_mul (h0 : S ≠ 0) (h : absExistsZero F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, ExistsFinImp3 F ℓ G y (powerOf n S) (n * a) := by
  filter_upwards [(tendsto_eq_gt_sInf h6 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn h8
  exact existsFin3 h6 (powerOf_ne_zero h0 n) ((div_lt_iff₀' (by exact_mod_cast h8)).1 hn)

theorem zero_lt_and_existsFin (h0 : S ≠ 0) (h : absExistsZero F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ ExistsFinImp3 F ℓ G y (powerOf n S) (n * a) :=
  ((eventually_gt_atTop 0).and (existsFin_powerOf_mul h6 h0 h)).exists

theorem ExistsFinImp3.mul_absExists_le {n : ℕ} (h : ExistsFinImp3 F ℓ G y (powerOf n S) r) (h0 : S ≠ 0) : n * absExistsZero F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [powerOf] using h.sub_padicValRat_le h6 (x := fun _ => Fin.elim0) (by simp [powerOf])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact sub_padicValRat_le_sInf_powerOf_div h6 hx hk
  · exact div_le_div_of_nonneg_right (h.sInf_le2 h6 (powerOf_ne_zero h0 n)) n.cast_nonneg

theorem ExistsFinImp3.le216 {n : ℕ} (h : ExistsFinImp3 F ℓ G y (powerOf n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    absExistsZero F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mul_absExists_le h6 h0) (by exact_mod_cast hn)

private theorem add7 (h : ∀ᶠ n : ℕ in atTop, ExistsFinImp3 F ℓ G y (powerOf n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, ExistsFinImp3 F ℓ G y (powerOf n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => ExistsFinImp3.existsFin7 (F := F) (ℓ := ℓ) (G := G) (y := y) (powerOf n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono h6 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono h6 (by linarith [le_max_right K 0])

private theorem existsFin_aux_eq_gt {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), ExistsFinImp3 F ℓ G y (powerOf n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    ExistsFinImp3 F ℓ G y (aux3 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := ExistsFinImp3.aux3 h6 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.aux286 h6 (ExistsImpEqGtDef.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [aux3, aux3, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [powerOf, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem absExists_sum_le_add {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → absExistsZero F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : absExistsZero F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have x2 (i : ι) : ∀ᶠ n : ℕ in atTop, ExistsFinImp3 F ℓ G y (powerOf n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show powerOf n (T i) = 0 from funext fun _ => by simp [powerOf, hi, hn.ne']]
      exact ExistsFinImp3.trivObj _
    · exact existsFin_powerOf_mul h6 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => add7 h6 (x2 i)
  refine NSAux17.le48 (c := ∑ i, K i) fun n => ExistsFinImp3.mul_absExists_le h6 ?_ h0
  rw [show powerOf n (∑ i, T i) = ∑ u : Fin n → ι, aux3 fun k => T (u k) from
    funext fun z => by simp only [powerOf, aux3, Finset.sum_apply, Fintype.prod_sum]]
  refine ExistsFinImp3.aux16 (fun u => existsFin_aux_eq_gt h6 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end CoreLib.Networks
