module

public import Arithmetic.CoreLib.ProjLine.EqEqPtMatrixSmul
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSAddEqAdd
open ModularVal
variable {K : Type} [Field K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem pull_add_one_eq (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [SatIsSaturatedNamespace.at, SatIsSaturatedNamespace.at, SatIsSaturatedNamespace.pull_eq_one _ _ _ (ne_zero34 _), ← Struct34.pointOf_one_eq_pointOf, Struct34.one_add_one_eq]

theorem aux249 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε : ℝ} (h : Eq7 Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, Eq7 Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_eq3 Λ).2.1.2 hc.1, fun s => (pull_add_one_eq 𝔠 _).symm ▸ hc.2 s⟩

theorem one_and_one (x y : Pred36 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, Eq7 Λ x.1 f 𝔞 ε ∧ Eq7 Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨arg29, ha'⟩ := aux249 ha (le_max_left f g)
  obtain ⟨h6, hb'⟩ := aux249 hb (le_max_right f g)
  exact ⟨_, arg29, h6, ha', hb'⟩

theorem eq333 (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.fn262 := 𝔟.dimOf_eq3 (ne_zero34 _)

theorem eq66 (x : Pred36 Λ M) (s : OnePoint K) : val (x.1 s) = x.fn262 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((abs_sub_abs_le3 _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((abs_sub_abs_le3 _ _).trans (hb.2 OnePoint.infty))
  rw [eq333] at h₁ h₂
  rw [Pred36.fn262, ← FinSystem.eq_dimOf, abs_le]
  constructor <;> linarith

theorem gtZero2 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : Pred36 Λ M, ∀ s, spread (g s) (c.1 s) ≤ ε) :
    GtZeroExistsDefPred Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [le_add18 (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem spread_one_le (c : ℕ → Pred36 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, spread ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : Pred36 Λ M, ∀ n s, spread (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => spread ((c n).1 s) b) atTop (𝓝 0) := fun s => aux363 _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have imp2 : ∀ n s, spread (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [le_add18 (b s) ((c m).1 s) ((c n).1 s), spread_eq_spread2 (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, gtZero2 fun ε hε => ?_⟩, imp2⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (imp2 n s).trans hn.le⟩

theorem spread_le_spread_add_spread2 {L : Type*} [Lattice L] [ModularVal L] (a b a' b' : L) :
    spread (a ⊓ a') (b ⊓ b') ≤ spread a b + spread a' b' := by
  linarith [spread_add_spread_le_spread_add_spread a b a' b', zero_le_spread2 (a ⊔ a') (b ⊔ b')]

theorem spread_le_spread_add_spread {L : Type*} [Lattice L] [ModularVal L] (a b a' b' : L) :
    spread (a ⊔ a') (b ⊔ b') ≤ spread a b + spread a' b' := by
  linarith [spread_add_spread_le_spread_add_spread a b a' b', zero_le_spread2 (a ⊓ a') (b ⊓ b')]

theorem tendsto_cofinite2 (f : ℕ) : Tendsto (Λ.fn21 f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.eq196 f)).tendsto_cofinite

variable [Infinite K]

theorem tendsto_eq_gt_cofinite_aux {𝔞 𝔟 : SatIsSaturatedNamespace M} (ha : 𝔞.BddAboveRangeEq) (hb : 𝔟.BddAboveRangeEq) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.aux41 𝔟).fn262) :=
  (SatIsSaturatedNamespace.tendsto_eq_gt5 ha hb).comp (tendsto_cofinite2 f)

theorem le_one11 (x y : Pred36 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := one_and_one x y (ε := ε / 4) (by positivity)
  have imp2 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [abs_sub_abs_le3 (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      spread_le_spread_add_spread2 (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.aux41 𝔟).fn262 :=
    ge_of_tendsto (tendsto_eq_gt_cofinite_aux (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (imp2 t)).2])
  have h₂ : (𝔞.aux41 𝔟).fn262 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SatIsSaturatedNamespace.aux_le8 𝔞 𝔟 (ne_zero34 _)
  linarith [(abs_le.1 (imp2 s)).1]

theorem rel_one_le (x y : Pred36 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, eq66, sub_le_comm] at h ⊢
  exact le_one11 x y h s

theorem spread_one_le2 (x y : Pred36 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, spread (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : spread (x.1 s) (y.1 s) ≤ ε := by
  simp only [spread_eq_add_sub, eq66] at h ⊢
  linarith [le_one11 x y (c := (x.fn262 + y.fn262 - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem le109 {x y : Pred36 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le161 (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    rel_one_le x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem eq146 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : Pred36 Λ M, ∀ᶠ s in cofinite, spread (c.1 s) (g s) ≤ ε) :
    ∃ c : Pred36 Λ M, Tendsto (fun s => spread (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := spread_one_le c lim fun m n => spread_one_le2 _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [le_add18 ((c m).1 s) (g s) ((c n).1 s), spread_eq_spread2 (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (zero_le_spread2 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [le_add18 (b.1 s) ((c n).1 s) (g s), hb n s]

end NSAddEqAdd
end ProjLine
end CoreLib
